// -*- mode: Bluespec; -*-

// One node's block tree (MoonBlokz security model §4, DEC-466): Ready-phase
// intake with the FR22 switch and FR21 admissibility, the FR58 bound and its
// reclaim, lazy deletion in the durable store, a crash at any point, and the
// FR59 restart with the FR2 candidate pick and the Ready-entry comparison.
//
// Abstractions: every block is valid (no Tier 3 failure); a block's FR21 value
// is a small number; `hash` stands for the block hash (lower wins a tie); no
// block leaves the window (the run is short), but FR21 admissibility follows
// it: before maturity every head is admissible, after it only a head whose tip
// is at least `S_head` (DEC-154). Twins and other nodes are not modelled yet.
module blocktree {
  // FR2's pick at a restart. 0: the highest tip sequence, then the lower hash
  // (before DEC-464). 1: the FR21 order over the whole tree (DEC-464 as
  // built). 3: the head-mark rule — once the chain had matured, the marked
  // blocks give the old S_head (M); every branch forking below the block at
  // M − H is dropped, and the FR21-best head with a tip of at least M wins;
  // before maturity, rule 1.
  const FR2_RULE: int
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

  // The durable store. A deletion frees only the in-memory slot; the bytes
  // stay until the slot is reused, and a restart re-admits them.
  var disk: Set[Block]
  // The in-memory block tree.
  var store: Set[Block]
  var activeHead: Block
  // Durable head marks: ids of blocks that were the active head. A slot's
  // mark is programmed with its block or later, never cleared in place.
  var marked: Set[int]
  // The head moved onto an already stored block and its mark is not
  // programmed yet: the call has not returned, so nothing is reported.
  var pendingMark: bool
  var nextId: int
  // Ghost: every block id ever reported `final` (FR40: at least H deep, and
  // only once the chain has matured).
  var finals: Set[int]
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

  // The reclaim deletes side branches only; the active chain stays.
  pure def reclaimed(s: Set[Block], hd: Block): Set[Block] =
    s.filter(b => onChain(b, hd) or withinBound(b, hd))

  pure def matured(hd: Block): bool = hd.seq + 1 >= W

  // FR21 admissibility (DEC-154): before maturity the whole genesis-anchored
  // tree; after it, a tip at least `S_tail + W − 1 = S_head`.
  pure def admissible(h: Block, hd: Block): bool = not(matured(hd)) or h.seq >= hd.seq

  pure def fr21Best(s: Set[Block]): Block =
    s.fold(NONE, (best, b) => if (outranks(b, best)) b else best)

  // FR40 `final`: on the active chain, at least H deep, chain matured.
  pure def finalsOf(s: Set[Block], hd: Block): Set[int] =
    if (matured(hd)) s.filter(b => onChain(b, hd) and b.seq <= hd.seq - H).map(b => b.id)
    else Set()

  // The highest marked sequence in `d`, or -1.
  pure def markedTop(d: Set[Block], m: Set[int]): int =
    d.filter(b => b.id.in(m)).fold(-1, (top, b) => if (b.seq > top) b.seq else top)

  // The tree a restart works on under rule 3: with the chain matured at the
  // marked top `top`, every block on or above the block at `top − H` that the
  // marked blocks at `top` share; otherwise the whole durable store.
  pure def restartTree(d: Set[Block], m: Set[int], top: int): Set[Block] =
    if (FR2_RULE == 3 and top + 1 >= W) {
      val root = d.filter(b => b.id.in(m) and b.seq == top)
        .fold((-1, -1), (r, b) => b.path.filter(p => p._2 == top - H).fold(r, (q, p) => p))
      val rootBlock = d.filter(b => b.id == root._1)
      d.filter(b => root.in(b.path) or rootBlock.exists(rb => (b.id, b.seq).in(rb.path)))
    } else d

  pure def restartPick(t: Set[Block], top: int): Block =
    if (FR2_RULE == 3 and top + 1 >= W) fr21Best(heads(t).filter(h => h.seq >= top))
    else if (FR2_RULE == 0) heads(t).fold(NONE, (best, b) => if (higherTip(b, best)) b else best)
    else fr21Best(heads(t))

  // ---- actions ----

  action init = all {
    disk' = Set(GENESIS),
    store' = Set(GENESIS),
    activeHead' = GENESIS,
    marked' = Set(0),
    pendingMark' = false,
    nextId' = 1,
    finals' = Set(),
    restartKeptWeight' = true,
  }

  // A block arrives on parent `p`. A head extension is judged before its save
  // and saved with its mark; a side block that outranks the head and is
  // admissible switches to it (FR22), its mark programmed afterwards.
  action receiveBlock(p: Block, v: int, sz: int, hs: int): bool = {
    val b = {
      id: nextId, parent: p.id, seq: p.seq + 1, value: v, size: sz, hash: hs,
      cum: p.cum + v, path: p.path.union(Set((nextId, p.seq + 1)))
    }
    val extends = p.id == activeHead.id
    val switches = not(extends) and outranks(b, activeHead) and admissible(b, activeHead)
    val newHead = if (extends or switches) b else activeHead
    val newStore = reclaimed(store.union(Set(b)), newHead)
    all {
      not(pendingMark),
      nextId < MAX_BLOCKS,
      p.in(store),
      disk.forall(x => x.hash != hs),
      // FR58 / FR60 intake: not W or more ahead, attached inside the bound.
      b.seq < activeHead.seq + W,
      withinBound(b, activeHead),
      disk' = disk.union(Set(b)),
      store' = newStore,
      activeHead' = newHead,
      marked' = if (extends) marked.union(Set(b.id)) else marked,
      pendingMark' = switches,
      nextId' = nextId + 1,
      finals' = if (switches) finals else finals.union(finalsOf(newStore, newHead)),
      restartKeptWeight' = restartKeptWeight,
    }
  }

  // The head mark of a switch target is programmed; the call returns.
  action mark = all {
    pendingMark,
    marked' = marked.union(Set(activeHead.id)),
    pendingMark' = false,
    finals' = finals.union(finalsOf(store, activeHead)),
    disk' = disk,
    store' = store,
    activeHead' = activeHead,
    nextId' = nextId,
    restartKeptWeight' = restartKeptWeight,
  }

  // A free slot is reused: the deleted block's bytes and its mark are gone.
  action reuse = {
    nondet x = disk.oneOf()
    all {
      not(x.in(store)),
      disk' = disk.exclude(Set(x)),
      marked' = marked.exclude(Set(x.id)),
      store' = store,
      activeHead' = activeHead,
      pendingMark' = pendingMark,
      nextId' = nextId,
      finals' = finals,
      restartKeptWeight' = restartKeptWeight,
    }
  }

  // A crash at any point, then FR59: rebuild from the durable store, FR2
  // picks a candidate, the Ready entry reclaims around it, compares the
  // remaining admissible heads and marks the resumed head.
  action restart = {
    val top = markedTop(disk, marked)
    val tree = restartTree(disk, marked, top)
    val pick = restartPick(tree, top)
    val entered = reclaimed(tree, pick)
    val resumed = fr21Best(heads(entered).filter(h => admissible(h, pick)))
    val resumedStore = reclaimed(entered, resumed)
    all {
      resumed.id >= 0,
      disk' = disk,
      store' = resumedStore,
      activeHead' = resumed,
      marked' = marked.union(Set(resumed.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = finals.union(finalsOf(resumedStore, resumed)),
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

  action step = any { receive, mark, reuse, restart }

  // ---- properties (security model §2–§3) ----

  // Local finality: a block once reported `final` stays on the active chain.
  val localFinality: bool = finals.forall(f => activeHead.path.exists(p => p._1 == f))

  // A restart never resumes on a lighter branch than the one it left (AR-029).
  val restartKeepsWeight: bool = restartKeptWeight

  // No admissible stored head is heavier than the active head.
  val noHeavierHead: bool =
    heads(store).filter(h => admissible(h, activeHead)).forall(h => h.cum <= activeHead.cum)

  // Once matured, the marked top is the active head's sequence (S_head never
  // falls), unless a switch's mark is still pending.
  val markedTopIsHead: bool =
    not(matured(activeHead)) or pendingMark or markedTop(disk, marked) == activeHead.seq

  val safety: bool = localFinality and restartKeepsWeight and noHeavierHead

  // ---- scenarios ----

  action receiveOn(pid: int, v: int, sz: int, hs: int): bool =
    receiveBlock(store.filter(x => x.id == pid).getOnlyElement(), v, sz, hs)

  // AR-029 (W = 4, H = 2): the node is on the heavier O (g, a1, o2 worth 2);
  // C forks at a1 and is longer (c2..c4) but worth 0.
  run ar029Setup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveOn(1, 2, 1, 2))
      .then(receiveOn(1, 0, 1, 3))
      .then(receiveOn(3, 0, 1, 4))
      .then(receiveOn(4, 0, 1, 5))
      .expect(activeHead.id == 2)

  // A heavier but shorter branch: the chain matures on #3 (seq 3, worth 0)
  // with #0 and #1 final; #4 forks at #1, worth 1, but its tip is below
  // S_head, so Ready never adopts it.
  run shorterHeavierSetup =
    init
      .then(receiveOn(0, 0, 2, 9))
      .then(receiveOn(1, 0, 1, 3))
      .then(receiveOn(2, 0, 1, 5))
      .then(receiveOn(1, 1, 1, 4))
      .expect(activeHead.id == 3 and finals == Set(0, 1))

  // A resurrected branch: #4 (worth 3) forks at #1 below a matured head and
  // is never adopted; the head moves on to #6, the reclaim frees #4's slot
  // (its bytes stay) and #0..#3 are final.
  run resurrectedSetup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveOn(1, 0, 1, 2))
      .then(receiveOn(2, 0, 1, 3))
      .then(receiveOn(1, 3, 1, 4))
      .then(receiveOn(3, 0, 1, 5))
      .then(receiveOn(5, 0, 1, 6))
      .expect(activeHead.id == 6 and not(store.exists(b => b.id == 4)) and finals == Set(0, 1, 2, 3))
}

// FR2 before DEC-464: the model must reproduce AR-029.
module blocktreeHighestTip {
  import blocktree(FR2_RULE = 0, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))
}

// DEC-464 as built: the FR21 order over the whole durable tree.
module blocktreeRanked {
  import blocktree(FR2_RULE = 1, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  // The restart resumes on #4; the bound, now measured from seq 2, admits a
  // branch forking at genesis, which outranks #4 and rewinds the final #1.
  run shorterHeavierTest =
    shorterHeavierSetup
      .then(restart)
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(not(localFinality))

  // The restart re-admits #4 and resumes on it, rewinding the final #2, #3.
  run resurrectedTest =
    resurrectedSetup.then(restart).expect(activeHead.id == 4 and not(localFinality))
}

// The head-mark rule (the Project Lead's concept, 2026-12-12).
module blocktreeMarked {
  import blocktree(FR2_RULE = 3, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  run shorterHeavierTest = shorterHeavierSetup.then(restart).expect(activeHead.id == 3 and safety)

  run resurrectedTest = resurrectedSetup.then(restart).expect(activeHead.id == 6 and safety)
}

// The head-mark rule on a larger window, for the simulator.
module blocktreeMarkedW6 {
  import blocktree(FR2_RULE = 3, W = 6, H = 3, MAX_BLOCKS = 12).*
}
