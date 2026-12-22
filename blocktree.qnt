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
// is at least `S_head` (DEC-154). Other nodes are not modelled yet.
//
// Twins (FR70) are ordinary siblings: two children of one parent by one
// creator, decided by FR21 (DEC-503; the hold and the approval rounds this
// model once ran are gone, Story 9.8 AC0). Penalties (FR72) are not modelled.
module blocktree {
  // FR2's pick at a restart. 0: the highest tip sequence, then the lower hash
  // (before DEC-464). 1: the FR21 order over the whole tree (DEC-464 as
  // built). 3: the head-mark rule — once the chain had matured, the marked
  // blocks give the old S_head (M); every branch forking below the block at
  // M − H is dropped, and the FR21-best head with a tip of at least M wins;
  // before maturity, rule 1.
  const FR2_RULE: int
  // Children one creator may sign on one parent (2: one twin pair).
  const MAX_TWINS: int
  // Falls back to Collecting: a failed switch restore (DEC-205) and a
  // restart whose FR3 pass over the marked candidate fails; the marks are
  // then rewritten slot by slot (DEC-469), with a crash possible between.
  const FALLBACKS: bool
  // DEC-469 also clears the marks on a failed switch restore (false: the
  // re-entry keeps them and applies the head-mark rule to the retained tree).
  const CLEAR_ON_RESTORE_FAIL: bool
  // A programmed mark can be lost (a flipped bit reads as unmarked).
  const DECAY: bool
  const W: int
  const H: int
  // Blocks ever created; bounds the state space.
  const MAX_BLOCKS: int

  pure val VALUES = 0.to(2)
  pure val SIZES = 1.to(2)
  pure val HASHES = 1.to(MAX_BLOCKS)
  pure val CREATORS = 1.to(2)

  // `path` holds (id, sequence) of the block and every ancestor; `cum` is the
  // sum of the FR21 per-block values along it, so two heads of one tree
  // compare by `cum` exactly as by their values above the shared base.
  type Block = {
    id: int, parent: int, seq: int, value: int, size: int, hash: int,
    creator: int, cum: int, path: Set[(int, int)]
  }

  pure val GENESIS: Block = {
    id: 0, parent: -1, seq: 0, value: 0, size: 1, hash: 0,
    creator: 0, cum: 0, path: Set((0, 0))
  }
  // Loses every comparison; the start of a fold that picks a best block.
  pure val NONE: Block = {
    id: -1, parent: -1, seq: -1, value: 0, size: 0, hash: MAX_BLOCKS + 1,
    creator: -1, cum: -1, path: Set()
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
  // Ghost: every block ever received.
  var created: Set[Block]
  // The node fell back to Collecting and is rewriting its marks away.
  var clearing: bool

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

  pure def byId(known: Set[Block], i: int): Block =
    known.fold(NONE, (r, b) => if (b.id == i) b else r)

  // The id of the block at sequence `q` on `b`'s chain, or -1.
  pure def pathIdAt(b: Block, q: int): int =
    b.path.fold(-1, (r, p) => if (p._2 == q) p._1 else r)

  pure def twinKey(x: Block): (int, int, int) = (x.creator, x.seq, x.parent)

  // FR59 / Ready entry over `tree0` with marks `m`: FR2 (the head-mark rule
  // when the marked top is matured), the reclaim around the pick, the
  // comparison of the admissible heads. Returns the resumed head and the tree
  // around it.
  pure def enterReady(tree0: Set[Block], m: Set[int]): (Block, Set[Block]) = {
    val top = markedTop(tree0, m)
    val tree = restartTree(tree0, m, top)
    val pick = restartPick(tree, top)
    val entered = reclaimed(tree, pick)
    val resumed = fr21Best(heads(entered).filter(h => admissible(h, pick)))
    (resumed, reclaimed(entered, resumed))
  }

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
    created' = Set(GENESIS),
    clearing' = false,
  }

  // A block arrives on parent `p`. A head extension is judged before its save
  // and saved with its mark; a side block that outranks the head and is
  // admissible switches to it (FR22), its mark programmed afterwards.
  action receiveBlock(p: Block, v: int, sz: int, hs: int, cr: int): bool = {
    val b = {
      id: nextId, parent: p.id, seq: p.seq + 1, value: v, size: sz, hash: hs,
      creator: cr, cum: p.cum + v, path: p.path.union(Set((nextId, p.seq + 1)))
    }
    val extends = p.id == activeHead.id
    val switches = not(extends) and outranks(b, activeHead) and admissible(b, activeHead)
    val newHead = if (extends or switches) b else activeHead
    val newStore = reclaimed(store.union(Set(b)), newHead)
    all {
      not(clearing),
      created.filter(x => twinKey(x) == twinKey(b)).size() < MAX_TWINS,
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
      created' = created.union(Set(b)),
      clearing' = clearing,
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
    created' = created,
    clearing' = clearing,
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
      created' = created,
      clearing' = clearing,
    }
  }

  // A crash at any point, then FR59: rebuild from the durable store, FR2
  // picks a candidate, the Ready entry reclaims around it, compares the
  // remaining admissible heads and marks the resumed head.
  action restart = {
    val e = enterReady(disk, marked)
    val resumed = e._1
    val resumedStore = e._2
    all {
      resumed.id >= 0,
      disk' = disk,
      store' = resumedStore,
      activeHead' = resumed,
      marked' = marked.union(Set(resumed.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = finals.union(finalsOf(resumedStore, resumed)),
      // After a failed FR3 pass the old head is gone (FR5): nothing to keep.
      restartKeptWeight' = (clearing or resumed.cum >= activeHead.cum),
      created' = created,
      // No durable phase marker: a restart mid-rewrite does not know it.
      clearing' = false,
    }
  }

  // A restart whose FR3 pass over the head-mark rule's candidate fails (a
  // block of it is unreadable): the failing block is deleted durably (FR5),
  // the node falls back to Collecting and rewrites its marks (DEC-469). Its
  // own chain failed, so its earlier `final` confirmations carry no
  // guarantee (security model §2).
  action restartFail = {
    val top = markedTop(disk, marked)
    val tree = restartTree(disk, marked, top)
    val pick = restartPick(tree, top)
    all {
      FALLBACKS,
      FR2_RULE == 3,
      top + 1 >= W,
      pick.id > 0,
      disk' = disk.exclude(Set(pick)),
      store' = disk.exclude(Set(pick)),
      activeHead' = activeHead,
      marked' = marked.exclude(Set(pick.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = Set(),
      restartKeptWeight' = true,
      created' = created,
      clearing' = true,
    }
  }

  // DEC-205: a switch's restore fails; the node falls back to Collecting on
  // its retained tree. DEC-469 rewrites the marks first; without it, the
  // re-entry applies the head-mark rule to the retained tree at once.
  action restoreFail = {
    val e = enterReady(store, marked)
    all {
      FALLBACKS,
      not(clearing),
      not(pendingMark),
      if (CLEAR_ON_RESTORE_FAIL) all {
        store' = store,
        activeHead' = activeHead,
        marked' = marked,
        finals' = finals,
        clearing' = true,
      } else all {
        e._1.id >= 0,
        store' = e._2,
        activeHead' = e._1,
        marked' = marked.union(Set(e._1.id)),
        finals' = finals.union(finalsOf(e._2, e._1)),
        clearing' = false,
      },
      disk' = disk,
      pendingMark' = false,
      nextId' = nextId,
      restartKeptWeight' = restartKeptWeight,
      created' = created,
    }
  }

  // DEC-469: one marked slot is rewritten without its mark.
  action clearMarkOf(x: int): bool = all {
    clearing,
    x.in(marked),
    marked' = marked.exclude(Set(x)),
    disk' = disk,
    store' = store,
    activeHead' = activeHead,
    pendingMark' = pendingMark,
    nextId' = nextId,
    finals' = finals,
    restartKeptWeight' = restartKeptWeight,
    created' = created,
    clearing' = clearing,
  }

  action clearMark = {
    nondet x = marked.union(Set(-99)).oneOf()
    all { FALLBACKS, x != -99, clearMarkOf(x) }
  }

  // With every mark gone, Collecting re-acquires: FR2 without marks is
  // DEC-464's FR21 order over the retained tree; the Ready entry marks the
  // resumed head.
  action reacquire = {
    val e = enterReady(store, Set())
    all {
      FALLBACKS,
      clearing,
      markedTop(disk, marked) == -1,
      e._1.id >= 0,
      disk' = disk,
      store' = e._2,
      activeHead' = e._1,
      marked' = marked.union(Set(e._1.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = finals.union(finalsOf(e._2, e._1)),
      restartKeptWeight' = restartKeptWeight,
      created' = created,
      clearing' = false,
    }
  }

  // A programmed mark is lost: the fail-safe encoding reads a flipped bit as
  // unmarked.
  action decayOf(x: int): bool = all {
    x.in(marked),
    marked' = marked.exclude(Set(x)),
    disk' = disk,
    store' = store,
    activeHead' = activeHead,
    pendingMark' = pendingMark,
    nextId' = nextId,
    finals' = finals,
    restartKeptWeight' = restartKeptWeight,
    created' = created,
    clearing' = clearing,
  }

  action decay = {
    nondet x = marked.union(Set(-99)).oneOf()
    all { DECAY, x != -99, decayOf(x) }
  }

  action receive = {
    nondet p = store.oneOf()
    nondet v = VALUES.oneOf()
    nondet sz = SIZES.oneOf()
    nondet hs = HASHES.oneOf()
    nondet cr = CREATORS.oneOf()
    receiveBlock(p, v, sz, hs, cr)
  }

  action step = any { receive, mark, reuse, restart, restartFail, restoreFail, clearMark, reacquire, decay }

  // ---- properties (security model §2–§3) ----

  // Local finality: a block once reported `final` stays on the active chain.
  val localFinality: bool = finals.forall(f => activeHead.path.exists(p => p._1 == f))

  // A restart never resumes on a lighter branch than the one it left (AR-029).
  val restartKeepsWeight: bool = restartKeptWeight

  // No admissible stored head is heavier than the active head. An
  // observation, not a guarantee: FR22 compares only the branch a trigger
  // names.
  val noHeavierHead: bool =
    heads(store).filter(h => admissible(h, activeHead)).forall(h => h.cum <= activeHead.cum)

  // DEC-508 / DEC-274: no `final` confirmation is ever disputed — no block at
  // or below a block once reported `final` has a stored twin inside the
  // switch bound. Over every block ever reported, not the currently `final`
  // ones: twins share their sequence, so for those the claim is always true
  // (Story 9.8 D3); this form fails once `S_head` falls after a report.
  val finalNeverDisputed: bool = finals.forall(f => not(byId(created, f).path.exists(p => {
    val y = byId(created, p._1)
    store.exists(t => t.id != y.id and twinKey(t) == twinKey(y) and t.seq >= activeHead.seq - H + 1)
  })))

  // Once matured, the marked top is the active head's sequence (S_head never
  // falls), unless a switch's mark is still pending.
  val markedTopIsHead: bool =
    not(matured(activeHead)) or pendingMark or clearing or markedTop(disk, marked) == activeHead.seq

  val safety: bool = localFinality and restartKeepsWeight and finalNeverDisputed

  // ---- scenarios ----

  // A block by a creator of its own (never a twin).
  action receiveOn(pid: int, v: int, sz: int, hs: int): bool =
    receiveBy(pid, v, sz, hs, 100 + hs)

  action receiveBy(pid: int, v: int, sz: int, hs: int, cr: int): bool =
    receiveBlock(byId(store, pid), v, sz, hs, cr)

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

  // Twins: creator 7 signs two children of #1. The node adopts #2 (worth 0)
  // and extends it to #3 (seq 3, matured); the twin #4 (worth 2) outranks it
  // once its child #5 (seq 3) makes the branch admissible.
  run twinSetup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7))
      .then(receiveOn(2, 0, 1, 3))
      .then(receiveBy(1, 2, 1, 4, 7))
      .then(receiveOn(4, 0, 1, 5))

  // D3: #1 (creator 7) is `final` below the head #3 (seq 3); #4 is the
  // heavier but shorter branch of `shorterHeavierSetup`.
  run disputedFinalSetup =
    init
      .then(receiveBy(0, 0, 2, 9, 7))
      .then(receiveOn(1, 0, 1, 3))
      .then(receiveOn(2, 0, 1, 5))
      .then(receiveOn(1, 1, 1, 4))
      .expect(activeHead.id == 3 and finals == Set(0, 1) and finalNeverDisputed)
}

// FR2 before DEC-464: the model must reproduce AR-029.
module blocktreeHighestTip {
  import blocktree(FR2_RULE = 0, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))
}

// DEC-464 as built: the FR21 order over the whole durable tree.
module blocktreeRanked {
  import blocktree(FR2_RULE = 1, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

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

  // The restart drops `S_head` to 2; a twin of the `final` #1 is admitted.
  // `localFinality` still holds: the disputed form reports it earlier.
  run disputedFinalTest =
    disputedFinalSetup
      .then(restart)
      .expect(activeHead.id == 4)
      .then(receiveBy(0, 0, 1, 8, 7))
      .expect(localFinality and not(finalNeverDisputed))
}

// The head-mark rule (the Project Lead's concept, 2026-12-12).
module blocktreeMarked {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  run shorterHeavierTest = shorterHeavierSetup.then(restart).expect(activeHead.id == 3 and safety)

  run resurrectedTest = resurrectedSetup.then(restart).expect(activeHead.id == 6 and safety)

  run disputedFinalTest =
    disputedFinalSetup.then(restart).expect(activeHead.id == 3 and safety).then(receiveBy(0, 0, 1, 8, 7)).fail()

  // Twins are ordinary siblings (DEC-503): the heavier one is adopted, and a
  // restart stays on it.
  run twinNoHoldTest =
    twinSetup.expect(activeHead.id == 5).then(mark).then(restart).expect(activeHead.id == 5 and safety)
}

// The head-mark rule on a larger window, for the simulator.
module blocktreeMarkedW6 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 12).*
}

// The 9.7 restart cases, without twins. DEC-469 as decided: a fall-back
// rewrites the marks slot by slot, then re-acquires by DEC-464.
module blocktreeFallback {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  // A failed switch restore on the matured chain of `shorterHeavierSetup`
  // (head #3, #0 and #1 final, the heavier but shorter #4 retained): the
  // marks are rewritten away, DEC-464 re-acquires on #4, and a branch from
  // genesis then rewinds the final #1.
  run restoreFailTest =
    shorterHeavierSetup
      .then(restoreFail)
      .then(clearMarkOf(0))
      .then(clearMarkOf(1))
      .then(clearMarkOf(2))
      .then(clearMarkOf(3))
      .then(reacquire)
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(not(localFinality))
}

// The alternative: a failed switch restore keeps the marks; only a failed
// FR3 pass over the marked candidate rewrites them.
module blocktreeFallbackKeep {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run restoreKeepTest = shorterHeavierSetup.then(restoreFail).expect(activeHead.id == 3 and safety)
}

// A lost mark: losing the head's mark lowers the marked top below S_head.
module blocktreeDecay {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = true, W = 4, H = 2, MAX_BLOCKS = 10).*

  // The head #3's mark is lost; the marked top is 2, not matured, so the
  // restart falls back to DEC-464, resumes on #4, and the final #1 is
  // rewound by a branch from genesis.
  run decayTest =
    shorterHeavierSetup
      .then(decayOf(3))
      .then(restart)
      .expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8))
      .expect(not(localFinality))
}
