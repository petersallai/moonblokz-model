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
// Twins (FR70): two children of one parent by one creator. The hold keeps a
// Ready node on the twin it adopted first unless the candidate's segment
// carries an approved fact block (FR71) proving the node's twin. A fact block
// at `f ≤ s + H − 1` opens a round, above that it is penalty-only (DEC-277
// (b)); while a round is open only its type-4 approval evidence extends the
// branch (DEC-277 (a), `FREEZE`), by `f + H`; due replays are abstracted
// away. Approvals are nondeterministic within the protocol's limits: at most
// one side per conflict and round index (a twin retry is a sibling fact
// block with its own index), and none on the side of a late twin — one that
// arrived when the other side was already at `s + H − 1`, so nobody adopted
// it (FR71). `TIMELY`: every branch that carries a twin of a known twin
// makes the fact block its next block (detection is never late). Penalties
// (FR72) are not modelled. `PROOF_TYPED`: as built since Story 6.13's review
// (P9), a fact block's proof is never itself a fact block, and the creator
// owes none. `RUN_PADDING`: as built, the run rules let the opener extend its
// open run with its own blocks other than fact blocks up to `f + H − 1`
// (Story 8.6 F16, F17).
module blocktree {
  // FR2's pick at a restart. 0: the highest tip sequence, then the lower hash
  // (before DEC-464). 1: the FR21 order over the whole tree (DEC-464 as
  // built). 3: the head-mark rule — once the chain had matured, the marked
  // blocks give the old S_head (M); every branch forking below the block at
  // M − H is dropped, and the FR21-best head with a tip of at least M wins;
  // before maturity, rule 1.
  const FR2_RULE: int
  // FR70's hold is applied (false: the calibration instance, no hold).
  const HOLD: bool
  // DEC-277 (a): a branch with an open round is frozen (false: calibration).
  const FREEZE: bool
  // Detection is never late (see above).
  const TIMELY: bool
  // Children one creator may sign on one parent (2: one twin pair).
  const MAX_TWINS: int
  // At most one twin conflict in a run (no second equivocation).
  const SINGLE_CONFLICT: bool
  // An approved fact block for the conflict lifts the hold whichever twin
  // it proves (false: only one proving the node's twin, as built).
  const LIFT_BY_KEY: bool
  // A penalty-only fact block for the conflict lifts the hold for a node
  // whose own chain carries no approved one (a candidate fix, examined).
  const PENALTY_LIFT: bool
  // A fact block's proof is never a fact block (Story 6.13 P9, as built;
  // false: Story 8.6 D7 (a), any twin is provable).
  const PROOF_TYPED: bool
  // The opener may extend its open run with its own blocks that are neither
  // fact blocks nor its approval, up to `f + H − 1` (as built; false: Story
  // 8.6 D8 (a) — only due replays, abstracted away here, and the approval).
  const RUN_PADDING: bool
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
  // `proves`: the twin a fact block proves, or -1. `approves`: the fact
  // block a type-4 approval evidence approves, or -1. `round`: a fact
  // block's round index.
  type Block = {
    id: int, parent: int, seq: int, value: int, size: int, hash: int,
    creator: int, proves: int, approves: int, round: int, cum: int, path: Set[(int, int)]
  }

  pure val GENESIS: Block = {
    id: 0, parent: -1, seq: 0, value: 0, size: 1, hash: 0,
    creator: 0, proves: -1, approves: -1, round: 0, cum: 0, path: Set((0, 0))
  }
  // Loses every comparison; the start of a fold that picks a best block.
  pure val NONE: Block = {
    id: -1, parent: -1, seq: -1, value: 0, size: 0, hash: MAX_BLOCKS + 1,
    creator: -1, proves: -1, approves: -1, round: 0, cum: -1, path: Set()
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
  // Ghost: every block ever received (a fact block's proof can name a twin
  // the node no longer holds).
  var created: Set[Block]
  // Ghost: per twin key (creator, sequence, parent), the block first adopted
  // on the active chain — in this Ready session, and ever.
  var adopted: Set[(int, int, int, int)]
  var adoptedEver: Set[(int, int, int, int)]
  // Ghost: no Ready head move has replaced a twin of the old chain by its
  // twin without a fact block proving the old one (FR70's hold).
  var noDirectTwinFlip: bool
  // Ghost: twins that arrived when the other side was already at
  // `s + H − 1` or above.
  var lateTwins: Set[int]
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

  // DEC-277 (b): a fact block opens a round only at `f ≤ s + H − 1`.
  pure def roundOpening(known: Set[Block], f: Block): bool =
    f.proves >= 0 and f.seq <= byId(known, f.proves).seq + H - 1

  pure def approvedOn(known: Set[Block], hd: Block, fid: int): bool =
    hd.path.exists(q => byId(known, q._1).approves == fid)

  // `hd`'s chain carries an approved fact block proving twin `yid`.
  pure def approvedProof(known: Set[Block], hd: Block, yid: int): bool =
    hd.path.exists(q => {
      val w = byId(known, q._1)
      w.proves == yid and approvedOn(known, hd, w.id)
    })

  // The round-opening fact block on `hd`'s chain whose round is open, or -1.
  pure def openRound(known: Set[Block], hd: Block): int =
    hd.path.fold(-1, (r, q) => {
      val f = byId(known, q._1)
      if (roundOpening(known, f) and not(approvedOn(known, hd, f.id))) f.id else r
    })

  // `hd`'s chain carries a fact block for the conflict of creator `c` at
  // sequence `s` (FR71: at most one per (c, s)).
  pure def hasFactFor(known: Set[Block], hd: Block, c: int, sq: int): bool =
    hd.path.exists(w => {
      val f = byId(known, w._1)
      f.proves >= 0 and byId(known, f.proves).creator == c and byId(known, f.proves).seq == sq
    })

  // The twins `hd`'s branch may prove next because it owes a fact block:
  // known twins of its blocks whose conflict has no fact block on the chain.
  pure def owedProofs(known: Set[Block], hd: Block): Set[int] =
    hd.path.fold(Set(), (acc, q) => {
      val y = byId(known, q._1)
      if (y.id <= 0 or hasFactFor(known, hd, y.creator, y.seq)) acc
      else acc.union(known.filter(z => z.id != y.id and twinKey(z) == twinKey(y)
        and not(PROOF_TYPED and z.proves >= 0)).map(z => z.id))
    })

  // A fact block of the other side for the same conflict and round index is
  // approved: a member supports one side per (c, s, k) (DEC-277 (c)).
  pure def otherSideApproved(known: Set[Block], f: Block): bool =
    known.exists(a => a.approves >= 0 and {
      val g = byId(known, a.approves)
      g.proves != f.proves and g.round == f.round
        and twinKey(byId(known, g.proves)) == twinKey(byId(known, f.proves))
    })

  // `hd`'s chain carries a fact block for `y`'s conflict: approved, or
  // penalty-only.
  pure def approvedForKey(known: Set[Block], hd: Block, y: Block): bool =
    hd.path.exists(q => {
      val w = byId(known, q._1)
      w.proves >= 0 and twinKey(byId(known, w.proves)) == twinKey(y) and approvedOn(known, hd, w.id)
    })
  pure def penaltyForKey(known: Set[Block], hd: Block, y: Block): bool =
    hd.path.exists(q => {
      val w = byId(known, q._1)
      w.proves >= 0 and twinKey(byId(known, w.proves)) == twinKey(y) and not(roundOpening(known, w))
    })

  // Moving from a chain holding twin `y` (head `fromHd`) to `toHd` is
  // allowed by FR70: an approved fact block proving `y`, or under the
  // switches above one for `y`'s conflict.
  pure def lifted(known: Set[Block], toHd: Block, fromHd: Block, y: Block): bool =
    approvedProof(known, toHd, y.id)
      or (LIFT_BY_KEY and approvedForKey(known, toHd, y))
      or (PENALTY_LIFT and penaltyForKey(known, toHd, y) and not(approvedForKey(known, fromHd, y)))

  // FR70 hold: `h`'s first block off `hd`'s chain is a twin of `hd`'s block
  // there, and the hold is not lifted.
  pure def held(known: Set[Block], h: Block, hd: Block): bool = {
    val q = forkSeq(h, hd) + 1
    val ci = pathIdAt(h, q)
    val ai = pathIdAt(hd, q)
    HOLD and ci >= 0 and ai >= 0 and byId(known, ci).creator == byId(known, ai).creator
      and not(lifted(known, h, hd, byId(known, ai)))
  }

  // Record the twin each key of `hd`'s chain adopted first.
  pure def adoptedAfter(ad: Set[(int, int, int, int)], known: Set[Block], hd: Block): Set[(int, int, int, int)] =
    hd.path.fold(ad, (acc, p) => {
      val x = byId(known, p._1)
      if (acc.exists(e => e._1 == x.creator and e._2 == x.seq and e._3 == x.parent)) acc
      else acc.union(Set((x.creator, x.seq, x.parent, x.id)))
    })

  // Moving from `fromHd` to `toHd` keeps every twin of `fromHd`'s chain, or
  // `toHd`'s chain carries a fact block proving it.
  pure def keepsOldTwins(known: Set[Block], fromHd: Block, toHd: Block): bool =
    fromHd.path.forall(p => {
      val y = byId(known, p._1)
      toHd.path.forall(q => {
        val z = byId(known, q._1)
        not(twinKey(z) == twinKey(y) and z.id != y.id) or lifted(known, toHd, fromHd, y)
      })
    })

  // `hd`'s chain keeps every adopted twin, or carries a fact block proving it.
  pure def keepsTwins(ad: Set[(int, int, int, int)], known: Set[Block], hd: Block): bool =
    ad.forall(e => hd.path.forall(p => {
      val z = byId(known, p._1)
      not(z.creator == e._1 and z.seq == e._2 and z.parent == e._3) or z.id == e._4
        or approvedProof(known, hd, e._4)
    }))

  // FR59 / Ready entry over `tree0` with marks `m`: FR2 (the head-mark rule
  // when the marked top is matured), the reclaim around the pick, the
  // comparison of the admissible, not held heads. Returns the resumed head
  // and the tree around it.
  pure def enterReady(tree0: Set[Block], m: Set[int], known: Set[Block]): (Block, Set[Block]) = {
    val top = markedTop(tree0, m)
    val tree = restartTree(tree0, m, top)
    val pick = restartPick(tree, top)
    val entered = reclaimed(tree, pick)
    val resumed = fr21Best(heads(entered).filter(h => admissible(h, pick) and not(held(known, h, pick))))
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
    adopted' = Set((0, 0, -1, 0)),
    adoptedEver' = Set((0, 0, -1, 0)),
    noDirectTwinFlip' = true,
    lateTwins' = Set(),
    clearing' = false,
  }

  // A block arrives on parent `p`. A head extension is judged before its save
  // and saved with its mark; a side block that outranks the head and is
  // admissible and not held switches to it (FR22), its mark programmed
  // afterwards. `pr`: the twin a fact block proves, or -1; `ap`: the fact
  // block an approval evidence approves, or -1; `rd`: a fact block's round.
  action receiveBlock(p: Block, v: int, sz: int, hs: int, cr: int, pr: int, ap: int, rd: int): bool = {
    val b = {
      id: nextId, parent: p.id, seq: p.seq + 1, value: v, size: sz, hash: hs,
      creator: cr, proves: pr, approves: ap, round: rd, cum: p.cum + v,
      path: p.path.union(Set((nextId, p.seq + 1)))
    }
    val known = created.union(Set(b))
    val extends = p.id == activeHead.id
    val switches = not(extends) and outranks(b, activeHead) and admissible(b, activeHead)
      and not(held(known, b, activeHead))
    val newHead = if (extends or switches) b else activeHead
    val newStore = reclaimed(store.union(Set(b)), newHead)
    val proof = byId(created, pr)
    val own = byId(created, pathIdAt(p, proof.seq))
    val fact = byId(created, ap)
    val open = openRound(created, p)
    val owed = owedProofs(created, p)
    val late = created.exists(y => y.id > 0 and twinKey(y) == twinKey(b)
      and created.exists(x => onChain(y, x) and x.seq >= y.seq + H - 1))
    all {
      not(clearing),
      // FR71 fact block: the proof is a twin of the branch's own block there.
      pr == -1 or (ap == -1 and proof.id >= 0 and own.id >= 0 and own.id != proof.id
        and twinKey(own) == twinKey(proof) and not(hasFactFor(created, p, proof.creator, proof.seq))
        and not(PROOF_TYPED and proof.proves >= 0)),
      created.filter(x => twinKey(x) == twinKey(b)).size() < MAX_TWINS,
      not(SINGLE_CONFLICT) or not(created.exists(x => x.id > 0 and twinKey(x) == twinKey(b)))
        or not(created.exists(x => x.id > 0 and twinKey(x) != twinKey(b)
          and created.exists(y => y.id != x.id and twinKey(y) == twinKey(x)))),
      pr >= 0 or rd == 0,
      // Type-4 approval evidence: for a round-opening fact block on this
      // chain, by `f + H`, one side per round, never on a late twin's side.
      ap == -1 or (fact.id >= 0 and onChain(fact, p) and roundOpening(created, fact)
        and not(approvedOn(created, p, ap)) and b.seq <= fact.seq + H
        and not(lateTwins.contains(pathIdAt(p, byId(created, fact.proves).seq)))
        and not(otherSideApproved(created, fact))),
      // DEC-277 (a): an open round is extended only by its approval — or, with
      // `RUN_PADDING`, by its opener's own blocks up to `f + H − 1`.
      not(FREEZE) or open == -1 or ap == open
        or (RUN_PADDING and pr == -1 and ap == -1 and cr == byId(created, open).creator
          and b.seq <= byId(created, open).seq + H - 1),
      // Timely detection: the fact block comes next.
      not(TIMELY) or open >= 0 or owed == Set() or owed.contains(pr),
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
      created' = known,
      adopted' = adoptedAfter(adopted, known, newHead),
      adoptedEver' = adoptedAfter(adoptedEver, known, newHead),
      noDirectTwinFlip' = (noDirectTwinFlip and keepsOldTwins(known, activeHead, newHead)),
      lateTwins' = if (late) lateTwins.union(Set(b.id)) else lateTwins,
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
    adopted' = adopted,
    adoptedEver' = adoptedEver,
    noDirectTwinFlip' = noDirectTwinFlip,
    lateTwins' = lateTwins,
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
      adopted' = adopted,
      adoptedEver' = adoptedEver,
      noDirectTwinFlip' = noDirectTwinFlip,
      lateTwins' = lateTwins,
      clearing' = clearing,
    }
  }

  // A crash at any point, then FR59: rebuild from the durable store, FR2
  // picks a candidate, the Ready entry reclaims around it, compares the
  // remaining admissible heads and marks the resumed head.
  action restart = {
    val e = enterReady(disk, marked, created)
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
      // A restart starts a new Ready session.
      adopted' = adoptedAfter(Set(), created, resumed),
      adoptedEver' = adoptedAfter(adoptedEver, created, resumed),
      // A restart is not a Ready switch; `twinKeptAcrossRestart` observes it.
      noDirectTwinFlip' = noDirectTwinFlip,
      lateTwins' = lateTwins,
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
      adopted' = adopted,
      adoptedEver' = adoptedEver,
      noDirectTwinFlip' = noDirectTwinFlip,
      lateTwins' = lateTwins,
      clearing' = true,
    }
  }

  // DEC-205: a switch's restore fails; the node falls back to Collecting on
  // its retained tree. DEC-469 rewrites the marks first; without it, the
  // re-entry applies the head-mark rule to the retained tree at once.
  action restoreFail = {
    val e = enterReady(store, marked, created)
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
      adopted' = adopted,
      adoptedEver' = adoptedEver,
      noDirectTwinFlip' = noDirectTwinFlip,
      lateTwins' = lateTwins,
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
    adopted' = adopted,
    adoptedEver' = adoptedEver,
    noDirectTwinFlip' = noDirectTwinFlip,
    lateTwins' = lateTwins,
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
    val e = enterReady(store, Set(), created)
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
      adopted' = adoptedAfter(Set(), created, e._1),
      adoptedEver' = adoptedAfter(adoptedEver, created, e._1),
      noDirectTwinFlip' = noDirectTwinFlip,
      lateTwins' = lateTwins,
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
    adopted' = adopted,
    adoptedEver' = adoptedEver,
    noDirectTwinFlip' = noDirectTwinFlip,
    lateTwins' = lateTwins,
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
    nondet pr = created.map(x => x.id).union(Set(-1)).oneOf()
    nondet ap = p.path.map(q => q._1).union(Set(-1)).oneOf()
    nondet rd = 0.to(1).oneOf()
    receiveBlock(p, v, sz, hs, cr, pr, ap, rd)
  }

  action step = any { receive, mark, reuse, restart, restartFail, restoreFail, clearMark, reacquire, decay }

  // ---- properties (security model §2–§3) ----

  // Local finality: a block once reported `final` stays on the active chain.
  val localFinality: bool = finals.forall(f => activeHead.path.exists(p => p._1 == f))

  // A restart never resumes on a lighter branch than the one it left (AR-029).
  val restartKeepsWeight: bool = restartKeptWeight

  // No admissible, not held stored head is heavier than the active head.
  // An observation, not a guarantee: FR22 compares only the branch a trigger
  // names, so after a switch away from the adopted twin's chain a heavier
  // branch the hold kept out waits for its next trigger (DEC-273).
  val noHeavierHead: bool =
    heads(store).filter(h => admissible(h, activeHead) and not(held(created, h, activeHead)))
      .forall(h => h.cum <= activeHead.cum)

  // FR70 hold, as specified: a Ready switch never replaces a twin on the
  // active chain by its twin without an approved fact block proving it.
  val twinHold: bool = noDirectTwinFlip

  // A stronger observation: within a Ready session the active chain keeps
  // every twin it adopted first. Not a guarantee: the hold is judged against
  // the current active chain and keeps no conflict state (DEC-273), so a
  // switch to a non-twin sibling and on to the held twin's branch adopts
  // the held twin without a fact block.
  val twinKept: bool = keepsTwins(adopted, created, activeHead)

  // The same across restarts (an observation: a restart has no memory of
  // which twin was adopted first).
  val twinKeptAcrossRestart: bool = keepsTwins(adoptedEver, created, activeHead)

  // DEC-274: no `final` confirmation is disputed — no block at or below it
  // has a stored twin within the switch bound without an approved fact
  // block for that conflict on the active chain.
  val finalNeverDisputed: bool = finalsOf(store, activeHead).forall(f => {
    val fs = byId(created, f).seq
    not(activeHead.path.exists(p => {
      val y = byId(created, p._1)
      y.seq <= fs and store.exists(t => t.id != y.id and twinKey(t) == twinKey(y)
        and t.seq >= activeHead.seq - H + 1
        and not(activeHead.path.exists(q => {
          val w = byId(created, q._1)
          w.proves >= 0 and twinKey(byId(created, w.proves)) == twinKey(y)
            and approvedOn(created, activeHead, w.id)
        })))
    }))
  })

  // Once matured, the marked top is the active head's sequence (S_head never
  // falls), unless a switch's mark is still pending.
  val markedTopIsHead: bool =
    not(matured(activeHead)) or pendingMark or clearing or markedTop(disk, marked) == activeHead.seq

  val safety: bool = localFinality and restartKeepsWeight and twinHold and finalNeverDisputed

  // DEC-277 (a)+(b): of two twins neither of which came late, every branch
  // through one that carries no approved fact block proving the other has
  // its head at most `s + H − 1`, so it can switch to an approved side
  // (`D = s ≥ S_head − H + 1`). Over every block received, as the network's
  // branches.
  // FR70/FR71: an approved fact block for the conflict of the node's twin,
  // on an admissible branch within the bound, lifts the hold — whichever of
  // the other twins it proves.
  val approvalLiftsHold: bool =
    heads(store).forall(h => {
      val q = forkSeq(h, activeHead) + 1
      val ai = pathIdAt(activeHead, q)
      val y = byId(created, ai)
      not(admissible(h, activeHead) and withinBound(h, activeHead) and ai > 0
        and h.path.exists(w => {
          val f = byId(created, w._1)
          f.proves >= 0 and twinKey(byId(created, f.proves)) == twinKey(y) and approvedOn(created, h, f.id)
        }))
      or not(held(created, h, activeHead))
    })

  val unapprovedBounded: bool =
    created.forall(y => created.forall(z =>
      not(y.id > 0 and z.id != y.id and twinKey(z) == twinKey(y)
        and not(lateTwins.contains(y.id)) and not(lateTwins.contains(z.id)))
      or created.forall(x => not(onChain(y, x)) or approvedProof(created, x, z.id)
        or x.seq <= y.seq + H - 1)))

  // ---- scenarios ----

  // A block by a creator of its own (never a twin).
  action receiveOn(pid: int, v: int, sz: int, hs: int): bool =
    receiveBy(pid, v, sz, hs, 100 + hs, -1)

  action receiveBy(pid: int, v: int, sz: int, hs: int, cr: int, pr: int): bool =
    receiveBlock(byId(store, pid), v, sz, hs, cr, pr, -1, 0)

  // A type-4 approval evidence for fact block `f`.
  action receiveApproval(pid: int, v: int, hs: int, f: int): bool =
    receiveBlock(byId(store, pid), v, 1, hs, 100 + hs, -1, f, 0)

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
  // and extends it to #3 (seq 3, matured); the twin #4 (worth 2) and its
  // child #5 (seq 3) outrank it, but the hold keeps #2.
  run twinSetup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveOn(2, 0, 1, 3))
      .then(receiveBy(1, 2, 1, 4, 7, -1))
      .then(receiveOn(4, 0, 1, 5))

  // Story 8.6 F16 (W = 6, H = 3): two conflicts due at once and an opener
  // that signs a fact block for each at one position. Creator 7 signs #2 and
  // #5 on #1 (s = 2), creator 8 signs #3 and #4 on #2 (s = 3); the node is on
  // #3. Opener 9 makes #6 (proves #5) and #7 (proves #4) on #3, both at 4 and
  // round-opening — twins of each other. Both rounds are approved (#8, #9):
  // they belong to different conflicts, so their members' ring keys differ.
  // #9's side is heavier, but #7 is a twin of the node's #6 and no fact block
  // for that pair lies on #9's chain, so the hold keeps the node on #8.
  run factTwinsSetup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(2, 0, 1, 3, 8, -1))
      .then(receiveBy(2, 0, 1, 4, 8, -1))
      .then(receiveBy(1, 0, 1, 5, 7, -1))
      .then(receiveBy(3, 0, 1, 6, 9, 5))
      .then(receiveBy(3, 0, 1, 7, 9, 4))
      .then(receiveApproval(6, 0, 8, 6))
      .then(receiveApproval(7, 2, 9, 7))
      .expect(activeHead.id == 8 and held(created, byId(store, 9), activeHead) and safety)

  // Story 8.6 F17 (W = 6, H = 3): one conflict (creator 7: #2, #3 on #1,
  // s = 2); the node's fact block #4 (by 9, at 3) opens a round. The opener
  // pads its run with its own blocks #5 and #6 at 4 — twins of each other —
  // and #7 at 5, and approves at 6 (#8). The nested conflict's fact block can
  // follow only the approval, at 7 > 4 + H − 1: penalty-only.
  run runPaddingSetup =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 0, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .expect(openRound(created, activeHead) == 4)
}

// FR2 before DEC-464: the model must reproduce AR-029.
module blocktreeHighestTip {
  import blocktree(FR2_RULE = 0, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))
}

// DEC-464 as built: the FR21 order over the whole durable tree.
module blocktreeRanked {
  import blocktree(FR2_RULE = 1, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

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
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 2 and safety)

  run shorterHeavierTest = shorterHeavierSetup.then(restart).expect(activeHead.id == 3 and safety)

  run resurrectedTest = resurrectedSetup.then(restart).expect(activeHead.id == 6 and safety)

  run twinHoldTest = twinSetup.expect(activeHead.id == 3 and safety)

  // A round: twins #2 (adopted) and #3 of creator 7 on #1 (s = 2). Each
  // side makes its fact block at 3 = s + H − 1 (round-opening); #3's side
  // is approved at 4 and the hold lifts; #2's side stays frozen at 3.
  run roundTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 2, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .then(receiveBy(3, 0, 1, 5, 8, 2))
      .expect(activeHead.id == 4)
      .then(receiveApproval(5, 0, 6, 5))
      .expect(activeHead.id == 6 and safety and unapprovedBounded)

  // A restart takes the FR21-best head at the marked top, #5: the twin the
  // node had held is adopted without a fact block, and no `final` is lost.
  // The detour: #6 by creator 8 is a non-twin sibling of #2; its child #7
  // (seq 3) outranks #3 and is adopted. Then #8 on #5 outranks #7, and #4 is
  // no twin of #7's chain, so the node adopts the held twin #4 without a
  // fact block. No `final` block is lost and the hold, as specified, holds.
  run twinDetourTest =
    twinSetup
      .then(receiveBy(1, 1, 1, 6, 8, -1))
      .then(receiveOn(6, 0, 1, 7))
      .expect(activeHead.id == 7)
      .then(mark)
      .then(receiveOn(5, 0, 1, 8))
      .expect(activeHead.id == 8)
      .then(mark)
      .expect(safety and not(twinKept))

  run twinRestartTest =
    twinSetup.then(restart).expect(activeHead.id == 5 and safety and not(twinKeptAcrossRestart))
}

// Calibration: without FR70's hold the node switches to the later twin.
module blocktreeMarkedNoHold {
  import blocktree(FR2_RULE = 3, HOLD = false, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run twinNoHoldTest = twinSetup.expect(activeHead.id == 5 and not(twinHold))
}

// The head-mark rule on a larger window, for the simulator.
module blocktreeMarkedW6 {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 12).*
}

// DEC-277 with timely detection: every unapproved side stays at or below
// `s + H − 1`.
module blocktreeTimely {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run roundTimelyTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 2, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .then(receiveBy(3, 0, 1, 5, 8, 2))
      .then(receiveApproval(5, 0, 6, 5))
      .expect(activeHead.id == 6 and safety and unapprovedBounded)
}

// Calibration: without DEC-277 (a) an unapproved side runs past `s + H − 1`.
module blocktreeTimelyNoFreeze {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = false, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run noFreezeTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 2, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .then(receiveOn(4, 0, 1, 5))
      .expect(not(unapprovedBounded))
}

// Late detection on one side: #2's side never learns of #3 and runs to 4
// with no fact block while #3's side is still at its twin. No approval #3's
// side gets can reach #2's side (`D = 2 < S_head − H + 1 = 3`).
module blocktreeLateOneSide {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run lateOneSideTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 2, 1, 3, 7, -1))
      .then(receiveOn(2, 0, 1, 4))
      .then(receiveOn(4, 0, 1, 5))
      .expect(activeHead.id == 5 and not(unapprovedBounded))

  // The other view: the node adopted #2, detected #3 in time and its fact
  // block #4 (at 3, round-opening) freezes its side. #3's side runs late to
  // #6 and makes a penalty-only fact block #7 (at 5): it opens no round and
  // is never approved, so the hold keeps the node on #4 for good; only an
  // approval of its own round moves it, and that needs the subgroup majority
  // on its side. Without twins the node would switch to #6's branch.
  run lateOtherViewTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 0, 2, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .then(receiveOn(3, 1, 1, 5))
      .then(receiveOn(5, 0, 1, 6))
      .then(receiveBy(6, 0, 1, 7, 8, 2))
      .expect(activeHead.id == 4 and heads(store).exists(h => h.id == 7 and held(created, h, activeHead)))
}

// DEC-277 with timely detection on a larger window, for the simulator.
module blocktreeTimelyW6 {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 12).*
}

// Three twins of one conflict: an approval proving one of them does not lift
// the hold for a node on the third.
module blocktreeThreeTwins {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 3, SINGLE_CONFLICT = false, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  // Creator 7 signs #2, #3 and #4 on #1 (s = 2); the node adopted #2 and
  // its fact block #5 proves #3. #3's side proves #4 (#6) and is approved
  // (#7): the majority stands there. The node stays held — the approved fact
  // block proves #4, not the node's twin — and its own round cannot be
  // approved, so it is stranded on its frozen side.
  run threeTwinsTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 4, 7, -1))
      .then(receiveBy(1, 2, 1, 2, 7, -1))
      .then(receiveBy(1, 0, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 5, 9, 3))
      .then(receiveBy(3, 1, 1, 6, 8, 4))
      .then(receiveApproval(6, 0, 7, 6))
      .expect(activeHead.id == 5 and not(approvalLiftsHold))
}

// DEC-277's own setting: one twin pair, detected in time. Every unapproved
// side stays at or below `s + H − 1`.
module blocktreeTimelySingle {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = true, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*
}

module blocktreeTimelySingleW6 {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = true, LIFT_BY_KEY = false, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 12).*
}

// Three twins with the hold lifted by the conflict: the node on the third
// twin follows the approved side.
module blocktreeThreeTwinsKey {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 3, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run threeTwinsKeyTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 4, 7, -1))
      .then(receiveBy(1, 2, 1, 2, 7, -1))
      .then(receiveBy(1, 0, 1, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 5, 9, 3))
      .then(receiveBy(3, 1, 1, 6, 8, 4))
      .then(receiveApproval(6, 0, 7, 6))
      .expect(activeHead.id == 7 and approvalLiftsHold and safety)
}

// The candidate fix for one-sided late detection: a penalty-only fact block
// lifts the hold for a node whose side has no approval.
module blocktreeLatePenaltyLift {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = true, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  // The stranded node of `lateOtherViewTest` now leaves for the late side —
  // but its own round was still open: if it is approved later (the subgroup
  // majority on its side), the node, at 5 > s + H − 1 = 3, can no longer
  // switch back. The fix pulls nodes off a side that may still win.
  run penaltyLiftDefectsTest =
    init
      .then(receiveOn(0, 0, 1, 1))
      .then(receiveBy(1, 0, 1, 2, 7, -1))
      .then(receiveBy(1, 0, 2, 3, 7, -1))
      .then(receiveBy(2, 0, 1, 4, 9, 3))
      .then(receiveOn(3, 1, 1, 5))
      .then(receiveOn(5, 0, 1, 6))
      .then(receiveBy(6, 0, 1, 7, 8, 2))
      .expect(activeHead.id == 7 and activeHead.seq > 3 and openRound(created, byId(created, 4)) == 4)
}

// Story 8.6 as built: a fact block never proves a fact block (6.13 P9) and
// the opener may pad its run (`run_rules`).
module blocktreeTwinsAsBuilt {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = true, RUN_PADDING = true, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 14).*

  // F16: no fact block can prove #6, so the hold between #6 and #7 never
  // lifts; #9's side owes only the penalty-only proof of #5.
  run factTwinsTypedTest =
    factTwinsSetup
      .expect(owedProofs(created, byId(store, 9)) == Set(5))
      .then(receiveBy(9, 0, 1, 10, 11, 6))
      .fail()

  // F17: the padded run pushes the nested conflict of #5 / #6 past its round
  // bound — its sides can never be approved — and DEC-277's bound breaks.
  run runPaddingTest =
    runPaddingSetup
      .then(receiveBy(4, 0, 1, 5, 9, -1))
      .then(receiveBy(4, 0, 1, 6, 9, -1))
      .then(receiveBy(5, 0, 1, 7, 9, -1))
      .then(receiveApproval(7, 0, 8, 4))
      .expect(activeHead.id == 8 and owedProofs(created, activeHead) == Set(6))
      .then(receiveBy(8, 0, 1, 9, 10, 6))
      .expect(not(roundOpening(created, activeHead)) and not(unapprovedBounded))
}

// Story 8.6 D7 (a) and D8 (a): any twin is provable, and an open run takes
// only its approval (due replays abstracted away).
module blocktreeTwinsFixed {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = true, MAX_TWINS = 2, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 14).*

  // D7: #9's side proves the node's #6 at 6 = 4 + H − 1 (round-opening), the
  // round is approved at 7 and the hold lifts: the node follows the heavier
  // side.
  run factTwinsProvableTest =
    factTwinsSetup
      .then(receiveBy(9, 0, 1, 10, 11, 6))
      .expect(activeHead.id == 8 and roundOpening(created, byId(store, 10)))
      .then(receiveApproval(10, 0, 11, 10))
      .then(mark)
      .expect(activeHead.id == 11 and safety and approvalLiftsHold)

  // D8: the opener cannot pad its open run.
  run runPaddingRefusedTest =
    runPaddingSetup
      .then(receiveBy(4, 0, 1, 5, 9, -1))
      .fail()
}

// The 9.7 restart cases, without twins. DEC-469 as decided: a fall-back
// rewrites the marks slot by slot, then re-acquires by DEC-464.
module blocktreeFallback {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 1, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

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
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 1, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10).*

  run restoreKeepTest = shorterHeavierSetup.then(restoreFail).expect(activeHead.id == 3 and safety)
}

// A lost mark: losing the head's mark lowers the marked top below S_head.
module blocktreeDecay {
  import blocktree(FR2_RULE = 3, HOLD = true, FREEZE = true, TIMELY = false, MAX_TWINS = 1, SINGLE_CONFLICT = false, LIFT_BY_KEY = true, PENALTY_LIFT = false, PROOF_TYPED = false, RUN_PADDING = false, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = true, W = 4, H = 2, MAX_BLOCKS = 10).*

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
