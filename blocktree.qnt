// -*- mode: Bluespec; -*-

// One node's block tree (MoonBlokz security model §4, DEC-466): Ready-phase
// intake with the FR22 switch, the FR58 bound and its reclaim, a crash at any
// point (also between a head move and its reclaim), and the FR59 restart with
// the FR2 candidate pick and the Ready-entry comparison.
//
// Abstractions: every block is valid (no Tier 3 failure); a block's FR21 value
// is a small number; `hash` stands for the block hash (lower wins a tie); no
// block leaves the window (the run is short), but FR21 admissibility follows
// the window: before maturity every head is admissible, after it only a head
// whose tip is at least `S_head` (DEC-154). Twins and other nodes are not
// modelled yet.
module blocktree {
  // FR2's pick inside one tree. 0: the highest tip sequence, then the
  // lower hash (before DEC-464). 1: the FR21 order — value, tip size, hash
  // (DEC-464 as built). 2: value, then the highest tip sequence, then the
  // lower hash (candidate fix).
  const FR2_RULE: int
  // true: a crash may fall between a head move and its reclaim (the reclaim's
  // deletions not yet durable). false: the reclaim is atomic with the move.
  const CRASH_BEFORE_RECLAIM: bool
  const W: int
  const H: int
  // Blocks ever created; bounds the state space.
  const MAX_BLOCKS: int

  pure val VALUES = 0.to(2)
  pure val SIZES = 1.to(2)
  pure val HASHES = 1.to(MAX_BLOCKS)

  // `path` holds (id, sequence) of the block and every ancestor; `cum` is the
  // sum of the FR21 per-block values along it, so two heads of one tree
  // compare by `cum` exactly as by their values above the shared base.
  type Block = {
    id: int, parent: int, seq: int, value: int, size: int, hash: int,
    cum: int, path: Set[(int, int)]
  }

  pure val GENESIS: Block = {
    id: 0, parent: -1, seq: 0, value: 0, size: 1, hash: 0,
    cum: 0, path: Set((0, 0))
  }
  // Loses every comparison; the start of a fold that picks a best block.
  pure val NONE: Block = {
    id: -1, parent: -1, seq: -1, value: 0, size: 0, hash: MAX_BLOCKS + 1,
    cum: -1, path: Set()
  }

  // The durable store: every retained block.
  var store: Set[Block]
  var activeHead: Block
  // A head move whose FR58 reclaim has not run yet (the crash window).
  var pendingReclaim: bool
  var nextId: int
  // Ghost: every block id ever reported `final` (FR40: at least H deep).
  var finals: Set[int]
  // Ghost: the subset reported while the chain was matured (S_head + 1 ≥ W).
  var maturedFinals: Set[int]
  // Ghost: the last restart resumed on a head at least as heavy as the one
  // it left.
  var restartKeptWeight: bool

  // ---- pure helpers ----

  // FR21 order: branch value, then the larger tip size, then the lower hash.
  pure def outranks(a: Block, b: Block): bool =
    a.cum > b.cum or (a.cum == b.cum and (a.size > b.size or (a.size == b.size and a.hash < b.hash)))

  // FR2 before DEC-464: the highest tip sequence, then the lower hash.
  pure def higherTip(a: Block, b: Block): bool =
    a.seq > b.seq or (a.seq == b.seq and a.hash < b.hash)

  pure def heads(s: Set[Block]): Set[Block] =
    s.filter(b => s.forall(c => c.parent != b.id))

  pure def onChain(b: Block, hd: Block): bool = (b.id, b.seq).in(hd.path)

  // The sequence of the last block `b`'s chain shares with `hd`'s chain;
  // the divergence point is one above it.
  pure def forkSeq(b: Block, hd: Block): int =
    b.path.intersect(hd.path).fold(-1, (m, p) => if (p._2 > m) p._2 else m)

  // FR58: a branch is kept while its divergence point D ≥ S_head − H + 1.
  pure def withinBound(b: Block, hd: Block): bool = forkSeq(b, hd) >= hd.seq - H

  // The reclaim deletes side branches only; the active chain stays (the
  // chain is shorter than `W`, so nothing leaves the window).
  pure def reclaimed(s: Set[Block], hd: Block): Set[Block] =
    s.filter(b => onChain(b, hd) or withinBound(b, hd))

  // FR21 admissibility (DEC-154): before maturity (`S_head + 1 < W`) the whole
  // genesis-anchored tree; after it, a tip at least `S_tail + W − 1 = S_head`.
  pure def admissible(h: Block, hd: Block): bool = hd.seq + 1 < W or h.seq >= hd.seq

  pure def fr21Best(s: Set[Block]): Block =
    s.fold(NONE, (best, b) => if (outranks(b, best)) b else best)

  // Value first, then the highest tip sequence, then the lower hash.
  pure def heavierThenHigher(a: Block, b: Block): bool =
    a.cum > b.cum or (a.cum == b.cum and higherTip(a, b))

  pure def fr2Pick(s: Set[Block]): Block =
    if (FR2_RULE == 1) fr21Best(heads(s))
    else if (FR2_RULE == 2) heads(s).fold(NONE, (best, b) => if (heavierThenHigher(b, best)) b else best)
    else heads(s).fold(NONE, (best, b) => if (higherTip(b, best)) b else best)

  pure def finalsOf(s: Set[Block], hd: Block): Set[int] =
    s.filter(b => onChain(b, hd) and b.seq <= hd.seq - H).map(b => b.id)

  pure def maturedFinalsOf(s: Set[Block], hd: Block): Set[int] =
    if (hd.seq + 1 >= W) finalsOf(s, hd) else Set()

  // ---- actions ----

  action init = all {
    store' = Set(GENESIS),
    activeHead' = GENESIS,
    pendingReclaim' = false,
    nextId' = 1,
    finals' = Set(),
    maturedFinals' = Set(),
    restartKeptWeight' = true,
  }

  // A block arrives on parent `p`. A head extension moves the head; a side
  // block switches the head when it outranks it (FR22, inside the bound by the
  // intake check). The reclaim of a head move is a separate step.
  action receiveBlock(p: Block, v: int, sz: int, hs: int): bool = {
    val b = {
      id: nextId, parent: p.id, seq: p.seq + 1, value: v, size: sz, hash: hs,
      cum: p.cum + v, path: p.path.union(Set((nextId, p.seq + 1)))
    }
    val newHead =
      if (p.id == activeHead.id or (outranks(b, activeHead) and admissible(b, activeHead))) b
      else activeHead
    all {
      not(pendingReclaim),
      nextId < MAX_BLOCKS,
      p.in(store),
      store.forall(x => x.hash != hs),
      // FR58 / FR60 intake: not W or more ahead, attached inside the bound.
      b.seq < activeHead.seq + W,
      withinBound(b, activeHead),
      store' = store.union(Set(b)),
      activeHead' = newHead,
      pendingReclaim' = newHead.id != activeHead.id,
      nextId' = nextId + 1,
      finals' = finals.union(finalsOf(store.union(Set(b)), newHead)),
      maturedFinals' = maturedFinals.union(maturedFinalsOf(store.union(Set(b)), newHead)),
      restartKeptWeight' = restartKeptWeight,
    }
  }

  action reclaim = all {
    pendingReclaim,
    store' = reclaimed(store, activeHead),
    pendingReclaim' = false,
    activeHead' = activeHead,
    nextId' = nextId,
    finals' = finals,
    maturedFinals' = maturedFinals,
    restartKeptWeight' = restartKeptWeight,
  }

  // A crash at any point, then FR59: rebuild from the store, FR2 picks a
  // candidate, the Ready entry reclaims around it and compares the remaining
  // heads (connect_side_branches + compare_and_switch).
  action restart = {
    val pick = fr2Pick(store)
    all {
      CRASH_BEFORE_RECLAIM or not(pendingReclaim),
      restartFrom(pick),
    }
  }

  action restartFrom(pick: Block): bool = {
    val entered = reclaimed(store, pick)
    val resumed = fr21Best(heads(entered).filter(h => admissible(h, pick)))
    all {
      store' = reclaimed(entered, resumed),
      activeHead' = resumed,
      pendingReclaim' = false,
      nextId' = nextId,
      finals' = finals.union(finalsOf(entered, resumed)),
      maturedFinals' = maturedFinals.union(maturedFinalsOf(entered, resumed)),
      restartKeptWeight' = resumed.cum >= activeHead.cum,
    }
  }

  action receive = {
    nondet p = store.oneOf()
    nondet v = VALUES.oneOf()
    nondet sz = SIZES.oneOf()
    nondet hs = HASHES.oneOf()
    receiveBlock(p, v, sz, hs)
  }

  action step = any { receive, reclaim, restart }

  // ---- properties (security model §2–§3) ----

  // Local finality: a block once reported `final` stays on the active chain.
  val localFinality: bool = finals.forall(f => activeHead.path.exists(p => p._1 == f))

  // The same, for confirmations reported once the chain had matured.
  val maturedFinality: bool = maturedFinals.forall(f => activeHead.path.exists(p => p._1 == f))

  // A restart never resumes on a lighter branch than the one it left (AR-029).
  val restartKeepsWeight: bool = restartKeptWeight

  // No admissible stored head is heavier than the active head (a heavier head
  // whose tip lies below S_head after maturity is not admissible, DEC-154).
  val noHeavierHead: bool =
    heads(store).filter(h => admissible(h, activeHead)).forall(h => h.cum <= activeHead.cum)

  val safety: bool = maturedFinality and localFinality and restartKeepsWeight and noHeavierHead

  // ---- scenario helpers ----

  action receiveOn(pid: int, v: int, sz: int, hs: int): bool =
    receiveBlock(store.filter(x => x.id == pid).getOnlyElement(), v, sz, hs)

  // AR-029 (W = 4, H = 2): the node is on the heavier O (g, a1, o2 worth 2);
  // C forks at a1 and is longer (c2..c4) but worth 0.
  run ar029Setup =
    init
      .then(receiveOn(0, 0, 1, 1)).then(reclaim)
      .then(receiveOn(1, 2, 1, 2)).then(reclaim)
      .then(receiveOn(1, 0, 1, 3))
      .then(receiveOn(3, 0, 1, 4))
      .then(receiveOn(4, 0, 1, 5))
      .expect(activeHead.id == 2)

  // Finality across a restart (W = 4, H = 2): the chain matures on #3 (seq 3,
  // worth 0) with #0 and #1 final; #4 forks at #1, worth 1 but its tip is
  // below S_head, so Ready never adopts it (not admissible). A restart then.
  run finalitySetup =
    init
      .then(receiveOn(0, 0, 2, 9)).then(reclaim)
      .then(receiveOn(1, 0, 1, 3)).then(reclaim)
      .then(receiveOn(2, 0, 1, 5)).then(reclaim)
      .then(receiveOn(1, 1, 1, 4))
      .expect(activeHead.id == 3 and maturedFinals == Set(0, 1))
      .then(restart)
}

// FR2 before DEC-464: the highest tip, then the lower hash. Must reproduce AR-029. A crash may fall before a reclaim.
module blocktreeHighestTip {
  import blocktree(FR2_RULE = 0, CRASH_BEFORE_RECLAIM = true, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))

  // The restart resumes on #3, the highest tip; #4 stays a side branch.
  run finalityTest = finalitySetup.expect(activeHead.id == 3 and maturedFinality and localFinality)
}

// FR2 before DEC-464: the highest tip, then the lower hash. Must reproduce AR-029. The reclaim is atomic with its head move.
module blocktreeHighestTipAtomic {
  import blocktree(FR2_RULE = 0, CRASH_BEFORE_RECLAIM = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))

  // The restart resumes on #3, the highest tip; #4 stays a side branch.
  run finalityTest = finalitySetup.expect(activeHead.id == 3 and maturedFinality and localFinality)
}

// FR2 as built (DEC-464): the FR21 order inside one tree. A crash may fall before a reclaim.
module blocktreeRanked {
  import blocktree(FR2_RULE = 1, CRASH_BEFORE_RECLAIM = true, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  // The restart resumes on #4, the heavier but shorter branch; the bound,
  // now measured from seq 2, admits #7 forking at genesis, which outranks #4
  // and rewinds the final #1.
  run finalityTest =
    finalitySetup
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(activeHead.id == 5 and not(maturedFinality))
}

// FR2 as built (DEC-464): the FR21 order inside one tree. The reclaim is atomic with its head move.
module blocktreeRankedAtomic {
  import blocktree(FR2_RULE = 1, CRASH_BEFORE_RECLAIM = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  // The restart resumes on #4, the heavier but shorter branch; the bound,
  // now measured from seq 2, admits #7 forking at genesis, which outranks #4
  // and rewinds the final #1.
  run finalityTest =
    finalitySetup
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(activeHead.id == 5 and not(maturedFinality))
}

// Candidate: value, then the highest tip sequence, then the lower hash. A crash may fall before a reclaim.
module blocktreeHeavierThenHigher {
  import blocktree(FR2_RULE = 2, CRASH_BEFORE_RECLAIM = true, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  // The restart resumes on #4, the heavier but shorter branch; the bound,
  // now measured from seq 2, admits #7 forking at genesis, which outranks #4
  // and rewinds the final #1.
  run finalityTest =
    finalitySetup
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(activeHead.id == 5 and not(maturedFinality))
}

// Candidate: value, then the highest tip sequence, then the lower hash. The reclaim is atomic with its head move.
module blocktreeHeavierThenHigherAtomic {
  import blocktree(FR2_RULE = 2, CRASH_BEFORE_RECLAIM = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  // The restart resumes on #4, the heavier but shorter branch; the bound,
  // now measured from seq 2, admits #7 forking at genesis, which outranks #4
  // and rewinds the final #1.
  run finalityTest =
    finalitySetup
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(activeHead.id == 5 and not(maturedFinality))
}
