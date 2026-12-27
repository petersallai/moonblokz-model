// -*- mode: Bluespec; -*-

// One node's block tree (MoonBlokz security model §4, DEC-466): Ready-phase
// intake with the FR22 switch and FR21 admissibility, the FR58 bound and its
// reclaim, lazy deletion in the durable store, a crash at any point, and the
// FR59 restart with the FR2 candidate pick and the Ready-entry comparison.
//
// Abstractions: a block fails Tier 3 iff its hash is in `BAD` (none in most
// instances); any other block is valid. A block's FR21 value is a small number; `hash` stands for the block hash (lower wins a tie).
// FR21 admissibility: before maturity every head is admissible, after it only
// a head whose tip is at least `S_head` (DEC-154). Other nodes are not
// modelled; `created` holds what they made, delivered in any order.
//
// Capacity (Story 9.8): the block table and the durable store share
// `CAPACITY` slots, `chain_heads` holds `MAX_HEADS` tips; a full one evicts one
// side branch (FR57, FR19) by `RULES`. A save overwrites a freed slot. A
// refused block changes nothing: the code's order (evict, judge, save) can
// lose a branch for a block it then refuses, which is not modelled.
//
// Twins (FR70) are ordinary siblings: two children of one parent by one
// creator, decided by FR21 (DEC-503; the hold and the approval rounds this
// model once ran are gone, Story 9.8 AC0). Penalties (FR72) are not modelled.
module blocktree {
  // The eviction rules (Story 9.8; Q1–Q7 and the code review's RD1–RD7).
  // `victim`: 0 FR57's order over every branch, a Stored one worth 0; 1
  //   DEC-522 (Stored first, farthest from `S_head`; then FR57's order).
  // `own`: the own-block exemption — 0 none, 1 at the block table only
  //   (DEC-274), 2 at both tables.
  // `trim`: the exemption keeps the own block and what lies below it, foreign
  //   blocks above it are evictable when a slot is needed (false: the whole
  //   branch is exempt).
  // `tip`: in Ready a Stored branch gives up only its tip when a slot is
  //   needed (false: the whole branch goes). A head entry takes it whole.
  // `kin`: 0 any branch may be the victim; 1 not one whose eviction deletes
  //   the arriving block's parent; 2 nor one that waits for the arriving
  //   block, i.e. descends from it; 3 that one gives up its tip, one block,
  //   when a slot has no other victim.
  // `compete`: a Stored arrival evicts only Stored branches.
  // `merge`: tips are counted after a reverse arrival merged (false: as built,
  //   the arriving parent takes a head entry first, D17).
  // `rebuild`: at a restart with too many tips, and in Collecting — 0 the
  //   lowest tip sequence goes, own branches included, over the whole store;
  //   1 the head-mark rule drops branches first, own branches go last, and the
  //   branches of the blocks marked at the marked top are never the victim; 2
  //   the same, but the one branch kept is FR2's pick; 3 the pick and, once
  //   matured, one branch with a block marked at the marked top (the one on
  //   the pick, else the lowest hash); 4 the same, but that one is the FR21
  //   best of them, which is the old head; 5 the same, but a branch FR2 cannot
  //   take goes before any other (DEC-655): the old head can be unmarked.
  // `headOwn`: in Collecting an own branch goes, last of all, for a head entry
  //   too (false: only for a slot; the arriving block is refused).
  // `yield`: who may take a slot when no other branch can go. 0: nobody. 1: an
  //   extension of the active head takes an exempt own branch, the one that
  //   forks lowest, one that waits for it last; below `kin` 3 a block that would become the active head
  //   takes the branch that waits for it. 2: any block that would become the
  //   active head takes the own branch too. Not for a head entry: an extension
  //   needs none, so the node cannot stall there.
  // `single`: a block that needs a slot and a head entry takes the head
  //   table's victim alone, a whole branch, which frees both; only without one
  //   the slot's victim, if that frees the entry too (false: a victim for each
  //   table, the second chosen after the first is gone).
  type Rules = { victim: int, own: int, trim: bool, tip: bool, kin: int, compete: bool, merge: bool, rebuild: int, headOwn: bool, yield: int, single: bool }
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
  // Slots of the block table and the store, and entries of `chain_heads`.
  const CAPACITY: int
  const MAX_HEADS: int
  const RULES: Rules
  // Blocks arrive in any order, also without their parent, and again after an
  // eviction (false: only on a retained parent, once).
  const ORPHANS: bool
  // The local node signs blocks, at its head and as DEC-200's sibling.
  const OWN: bool
  // A persistent fault keeps the node in Collecting for a while (DEC-485).
  const COLLECT: bool
  // Hashes of the blocks that fail Tier 3 (Story 9.7). A side block's Tier 3
  // runs only when a switch walks it; the failing block goes with its
  // descendants, and the original chain is restored.
  const BAD: Set[int]
  // What FR22 compares after such a failure (DEC-193). 0: nothing (as built).
  // 1: the other heads this admission connected. 2: those, and the failed
  // branch's new tip, the parent of the deleted block. 3: every side head.
  const RETRY: int
  // Story 9.9. The head mark of an extension is programmed at the end of the
  // call, as for every other head move (false: in the block's own write).
  const LATE: bool
  // A slot fails its integrity check in a running node (DEC-320). 0: never.
  // 1: the slot is released and the block fetched again; a hole in the active
  // chain sends the node to Collecting (DEC-525). 2: the same, and the node's
  // earlier `final` confirmations carry no guarantee from there on (the rule
  // Story 9.9 D4 ratified; the marks that are left stay). 3: the block keeps its
  // place in the tree, and the copy fetched by its hash is written over the
  // slot, with the mark if the block is on the active chain.
  const LOST: int
  // A failed FR3 pass rewrites the marks only when the deletion takes a marked
  // block (false: whenever `restartFail` runs, DEC-469 as worded).
  const WIPE_MARKED: bool

  pure val VALUES = 0.to(2)
  pure val SIZES = 1.to(2)
  pure val HASHES = 1.to(MAX_BLOCKS)
  pure val CREATORS = 1.to(2)
  pure val LOCAL = 50
  pure val SLOT = 1
  pure val HEAD = 2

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
  // Ghost: what evictions and refusals have happened (witnesses).
  var seen: Set[str]
  // The node is in Collecting on its retained tree, its marks kept.
  var collecting: bool
  // The node fell back to Collecting and is rewriting its marks away.
  var clearing: bool
  // Blocks whose slot failed its integrity check and is not repaired yet.
  var missing: Set[int]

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

  pure def maxInt(a: int, b: int): int = if (a > b) a else b

  // The highest sequence of `b`'s chain that `s` does not hold, or -1.
  pure def missTop(b: Block, s: Set[Block]): int = {
    val ids = s.map(x => x.id)
    b.path.fold(-1, (m, p) => if (p._2 > m and not(p._1.in(ids))) p._2 else m)
  }

  // Connected: held without a gap down to the active chain of `hd`.
  pure def linked(b: Block, s: Set[Block], hd: Block): bool = missTop(b, s) < forkSeq(b, hd)

  // The sweeps at a head move: the active chain keeps the window and the
  // horizon (DEC-206); a Connected branch is kept inside the bound (DEC-208);
  // a Stored fragment while its missing parent lies above `S_head − H` and
  // above the tail.
  pure def reclaimed(s: Set[Block], hd: Block): Set[Block] = {
    val limit = maxInt(hd.seq + 1 - H, maxInt(0, hd.seq - W + 1) + 1)
    s.filter(b =>
      if (onChain(b, hd)) b.seq > hd.seq - W - H
      else {
        val m = missTop(b, s)
        if (m < forkSeq(b, hd)) withinBound(b, hd) else m + 1 > limit
      })
  }

  pure def matured(hd: Block): bool = hd.seq + 1 >= W

  // FR21 admissibility (DEC-154): before maturity the whole genesis-anchored
  // tree; after it, a tip at least `S_tail + W − 1 = S_head`.
  pure def admissible(h: Block, hd: Block): bool = not(matured(hd)) or h.seq >= hd.seq

  pure def fr21Best(s: Set[Block]): Block =
    s.fold(NONE, (best, b) => if (outranks(b, best)) b else best)

  // ---- Tier 3 failures and the retry (Story 9.7, DEC-193) ----

  // The lowest block of `h`'s chain above `hd`'s that fails Tier 3, or NONE.
  pure def offender(h: Block, s: Set[Block], hd: Block): Block =
    s.filter(b => b.hash.in(BAD) and onChain(b, h) and not(onChain(b, hd)))
      .fold(NONE, (r, b) => if (r.id < 0 or b.seq < r.seq) b else r)

  pure def without(s: Set[Block], x: Block): Set[Block] = s.filter(b => not(onChain(x, b)))

  type Settled = { tree: Set[Block], hd: Block, cands: Set[int], done: bool, failed: int }

  // The continuation over stored children of the head: the best-ranked child
  // each time; one that fails goes with its descendants.
  pure def continued(s: Set[Block], hd0: Block): Settled =
    1.to(MAX_BLOCKS).fold({ tree: s, hd: hd0, cands: Set(), done: false, failed: 0 }, (w, i) => {
      val c = fr21Best(w.tree.filter(b => b.parent == w.hd.id))
      if (c.id < 0) w
      else if (c.hash.in(BAD)) { ...w, tree: without(w.tree, c) }
      else { ...w, hd: c }
    })

  // FR22 over `cands0` from the head `hd0`: the best admissible one that
  // outranks the head is switched to; if its walk fails, `RETRY` decides what
  // is compared next.
  pure def settled(s: Set[Block], hd0: Block, cands0: Set[int]): Settled =
    1.to(MAX_BLOCKS).fold({ tree: s, hd: hd0, cands: cands0, done: false, failed: 0 }, (w, i) => {
      val c = fr21Best(heads(w.tree).filter(h => h.id.in(w.cands) and h.id != w.hd.id
        and admissible(h, w.hd) and linked(h, w.tree, w.hd)))
      if (w.done or c.id < 0 or not(outranks(c, w.hd))) { ...w, done: true }
      else {
        val x = offender(c, w.tree, w.hd)
        if (x.id < 0) { ...w, hd: c, done: true }
        else {
          val t = without(w.tree, x)
          { tree: t, hd: w.hd, done: RETRY == 0, failed: w.failed + 1,
            cands: if (RETRY == 3) heads(t).map(h => h.id)
              else if (RETRY == 2) w.cands.union(Set(x.parent)) else w.cands }
        }
      }
    })

  // FR40 `final`: on the active chain, at least H deep, chain matured.
  pure def finalsOf(s: Set[Block], hd: Block): Set[int] =
    if (matured(hd)) s.filter(b => onChain(b, hd) and b.seq <= hd.seq - H).map(b => b.id)
    else Set()

  // The highest marked sequence in `d`, or -1.
  pure def markedTop(d: Set[Block], m: Set[int]): int =
    d.filter(b => b.id.in(m)).fold(-1, (top, b) => if (b.seq > top) b.seq else top)

  // The block at sequence `q` that `b` descends from through held blocks, or -1.
  pure def heldAt(b: Block, d: Set[Block], q: int): int =
    if (missTop(b, d) < q) b.path.fold(-1, (r, p) => if (p._2 == q) p._1 else r) else -1

  // The tree a restart works on under rule 3: with the chain matured at the
  // marked top `top`, without the blocks known to leave the marked chain below
  // its block at `top - H` (the root); otherwise the whole durable store. A
  // node knows a block's ancestry only through the blocks it holds: a gap in
  // the marked chain above the root hides the root, a gap in a branch hides
  // where that branch forks, and what is hidden stays.
  pure def restartTree(d: Set[Block], m: Set[int], top: int): Set[Block] =
    if (FR2_RULE == 3 and top + 1 >= W) {
      val at = top - H
      val rootId = d.filter(b => b.id.in(m) and b.seq == top)
        .fold(-1, (r, b) => { val i = heldAt(b, d, at) if (i >= 0) i else r })
      if (rootId < 0) d
      else {
        val root = d.filter(b => b.id == rootId).fold(NONE, (_, b) => b)
        d.filter(b =>
          if (b.seq >= at) heldAt(b, d, at).in(Set(-1, rootId))
          else {
            val f = forkSeq(b, root)
            f == b.seq or missTop(b, d) >= f or missTop(root, d) >= f
          })
      }
    } else d

  // A candidate is held without a gap for `W + H` blocks or down to #0.
  pure def complete(h: Block, s: Set[Block]): bool = missTop(h, s) < maxInt(0, h.seq - W - H + 1)

  pure def restartPick(t: Set[Block], top: int): Block = {
    val hs = heads(t).filter(h => complete(h, t))
    if (FR2_RULE == 3 and top + 1 >= W) fr21Best(hs.filter(h => h.seq >= top))
    else if (FR2_RULE == 0) hs.fold(NONE, (best, b) => if (higherTip(b, best)) b else best)
    else fr21Best(hs)
  }

  pure def byId(known: Set[Block], i: int): Block =
    known.fold(NONE, (r, b) => if (b.id == i) b else r)

  // The id of the block at sequence `q` on `b`'s chain, or -1.
  pure def pathIdAt(b: Block, q: int): int =
    b.path.fold(-1, (r, p) => if (p._2 == q) p._1 else r)

  pure def twinKey(x: Block): (int, int, int) = (x.creator, x.seq, x.parent)

  // ---- eviction (FR19, FR57, DEC-522) ----

  // What evicting tip `h` deletes: from the tip down to the nearest block
  // another tip or the active chain needs.
  pure def branchOf(h: Block, s: Set[Block], hd: Block): Set[Block] = {
    val others = heads(s).filter(k => k.id != h.id)
    val m = missTop(h, s)
    s.filter(x => (x.id, x.seq).in(h.path) and x.seq > m and not(onChain(x, hd))
      and others.forall(k => not((x.id, x.seq).in(k.path) and x.seq > missTop(k, s))))
  }

  // The same with the own-block exemption: own blocks above `S_tail`.
  pure def evictable(h: Block, s: Set[Block], hd: Block, trigger: int): Set[Block] = {
    val del = branchOf(h, s, hd)
    val own = del.filter(x => x.creator == LOCAL and x.seq > hd.seq - W + 1)
    if (own == Set() or RULES.own == 0 or (RULES.own == 1 and trigger == HEAD)) del
    else if (RULES.trim and trigger == SLOT) {
      val top = own.fold(-1, (t, x) => if (x.seq > t) x.seq else t)
      del.filter(x => x.seq > top)
    } else Set()
  }

  type Cand = { h: Block, del: Set[Block], stored: bool }
  pure val NO_CAND: Cand = { h: NONE, del: Set(), stored: false }

  // FR57's order: `a` goes before `b`.
  pure def fr57Before(a: Cand, b: Cand): bool = {
    val va = if (a.stored) 0 else a.h.cum
    val vb = if (b.stored) 0 else b.h.cum
    va < vb or (va == vb and (a.h.seq < b.h.seq or (a.h.seq == b.h.seq
      and (a.h.creator < b.h.creator or (a.h.creator == b.h.creator and a.h.hash < b.h.hash)))))
  }
  pure def lowerTip(a: Block, b: Block): bool = a.seq < b.seq or (a.seq == b.seq and a.hash < b.hash)
  pure def distance(a: Block, hd: Block): int = if (a.seq > hd.seq) a.seq - hd.seq else hd.seq - a.seq

  pure def goesBefore(a: Cand, b: Cand, hd: Block, coll: bool): bool =
    if (b.h.id < 0) true
    else if (coll) lowerTip(a.h, b.h)
    else if (RULES.victim == 0) fr57Before(a, b)
    else if (a.stored != b.stored) a.stored
    else if (a.stored) {
      val da = distance(a.h, hd)
      val db = distance(b.h, hd)
      da > db or (da == db and a.h.hash < b.h.hash)
    } else fr57Before(a, b)

  // The blocks marked at the marked top of `s`.
  pure def topMarked(s: Set[Block], m: Set[int]): Set[int] = {
    val top = markedTop(s, m)
    s.filter(b => b.id.in(m) and b.seq == top).map(b => b.id)
  }

  // The tips' blocks a rebuild, or an eviction in Collecting, must keep.
  pure def keptTips(s: Set[Block], m: Set[int]): Set[int] =
    if (RULES.rebuild == 0) Set()
    else if (RULES.rebuild == 1) topMarked(s, m)
    else {
      val top = markedTop(s, m)
      val pick = restartPick(restartTree(s, m, top), top)
      val tops = s.filter(b => b.id.in(m) and b.seq == top)
      val onPick = tops.filter(b => (b.id, b.seq).in(pick.path))
      val one = if (RULES.rebuild >= 4) fr21Best(tops)
        else (if (onPick != Set()) onPick else tops).fold(NONE, (r, b) => if (b.hash < r.hash) b else r)
      if (RULES.rebuild >= 3 and top + 1 >= W) Set(pick.id, one.id) else Set(pick.id)
    }

  // `b` would become the active head of a node on `hd`.
  pure def leads(b: Block, s: Set[Block], hd: Block): bool =
    b.parent == hd.id or (linked(b, s.union(Set(b)), hd) and outranks(b, hd) and admissible(b, hd))

  pure def descends(h: Block, b: Block): bool = (b.id, b.seq).in(h.path)
  pure def ownAbove(d: Set[Block], hd: Block): bool = d.exists(x => x.creator == LOCAL and x.seq > hd.seq - W + 1)

  // The one victim in `s` when `b` needs a slot (`SLOT`) or a head entry
  // (`HEAD`); `s` already holds `b` in the second case.
  pure def victim(s: Set[Block], hd: Block, coll: bool, m: Set[int], trigger: int, b: Block): Cand = {
    val orphan = not(coll) and not(linked(b, s.union(Set(b)), hd))
    val kept = if (coll) keptTips(s, m) else Set()
    val first = heads(s).filter(h => h.id != b.id and h.id != hd.id)
      // As built, a branch that waits for `b` is still Stored here.
      .map(h => { h: h, del: if (RULES.tip and not(coll) and trigger == SLOT and h.creator != LOCAL
          and not(linked(h, s, hd))) Set(h) else evictable(h, s, hd, trigger),
        stored: not(linked(h, if (RULES.merge) s else s.exclude(Set(b)), hd)) })
      .filter(c => c.del != Set()
        and not(RULES.kin >= 1 and c.del.exists(x => x.id == b.parent))
        and not(RULES.kin >= 2 and descends(c.h, b))
        and not(RULES.merge and b.in(c.del))
        and not(RULES.compete and orphan and not(c.stored))
        and not(c.del.exists(x => x.id.in(kept))))
      .fold(NO_CAND, (v, c) => if (goesBefore(c, v, hd, coll)) c else v)
    // `kin` 3: the branch that waits for `b` gives up its tip, whatever `b` is.
    val tips = if (RULES.kin < 3 or coll or trigger != SLOT) Set()
      else heads(s).filter(h => h.id != hd.id and h.creator != LOCAL and descends(h, b))
        .map(h => { h: h, del: Set(h), stored: true })
    // In Collecting an own branch goes last of all: nothing reclaims there.
    val ownLast = if (not(coll) or (trigger != SLOT and not(RULES.headOwn))) NO_CAND
      else heads(s).filter(h => h.id != b.id)
        .map(h => { h: h, del: branchOf(h, s, hd), stored: true })
        .filter(c => c.del != Set() and not(descends(c.h, b))
          and not(c.del.exists(x => x.id == b.parent or x.id.in(kept))))
        .fold(NO_CAND, (v, c) => if (goesBefore(c, v, hd, coll)) c else v)
    if (first.h.id >= 0) first
    else if (ownLast.h.id >= 0) ownLast
    else if (tips != Set()) tips.fold(NO_CAND, (v, c) => if (goesBefore(c, v, hd, coll)) c else v)
    else if (RULES.yield == 0 or coll or trigger != SLOT or not(leads(b, s, hd))) first
    else heads(s).filter(h => h.id != hd.id and h.id != b.id)
      .map(h => { h: h, del: branchOf(h, s, hd), stored: not(linked(h, s, hd)) })
      .filter(c => c.del != Set() and not(c.del.exists(x => x.id == b.parent))
        and (b.parent == hd.id or RULES.yield == 2
          or not(ownAbove(c.del, hd))))
      .fold(NO_CAND, (v, c) =>
        // An own branch that waits for `b` goes last: without it the node
        // would sign a second child of its new head. A foreign one (`kin` 2)
        // goes first, it can be asked for again.
        if (v.h.id >= 0 and descends(c.h, b) != descends(v.h, b)) {
          if (descends(c.h, b) == ownAbove(if (descends(c.h, b)) c.del else v.del, hd)) v else c
        }
        else if (v.h.id < 0 or forkSeq(c.h, hd) < forkSeq(v.h, hd)
          or (forkSeq(c.h, hd) == forkSeq(v.h, hd) and lowerTip(c.h, v.h))) c else v)
  }

  // Some foreign block could free a slot for `b`.
  pure def foreignLeft(s: Set[Block], hd: Block, coll: bool, m: Set[int], b: Block): bool = {
    val kept = if (coll) keptTips(s, m) else Set()
    heads(s).exists(h => {
      val del = evictable(h, s, hd, SLOT)
      h.id != hd.id and h.id != b.id and if (descends(h, b)) (RULES.kin == 3 and not(coll) and h.creator != LOCAL)
        else del != Set() and not(ownAbove(del, hd)) and not(del.exists(x => x.id == b.parent or x.id.in(kept)))
    })
  }

  type Admission = { ok: bool, tree: Set[Block], afterSlot: Set[Block], what: Set[str] }

  pure def noteIf(c: bool, w: str): Set[str] = if (c) Set(w) else Set()

  // Admits `b` to `s`: a slot first, then its head entry; at most one eviction
  // for each. Without a victim `b` is refused.
  pure def admit(s: Set[Block], hd: Block, coll: bool, m: Set[int], b: Block): Admission = {
    val slotNeeded = s.size() >= CAPACITY
    val su = s.union(Set(b))
    val whole = if (RULES.single and slotNeeded and heads(su).size() > MAX_HEADS)
      victim(su, hd, coll, m, HEAD, b) else NO_CAND
    val v1 = if (whole.h.id >= 0) whole
      else if (slotNeeded) victim(s, hd, coll, m, SLOT, b) else NO_CAND
    val sa = s.exclude(v1.del)
    val sb = sa.union(Set(b))
    val tooMany = heads(sb).size() > MAX_HEADS
    val headNeeded =
      if (RULES.merge) tooMany
      else heads(sa).size() >= MAX_HEADS and not(heads(sa).exists(h => h.id == b.parent))
    val v2 = if (headNeeded) victim(sb, hd, coll, m, HEAD, b) else NO_CAND
    val del2 = v2.del.exclude(Set(b))
    val gone = v1.del.union(del2)
    val orphan = not(coll) and not(linked(b, s.union(Set(b)), hd))
    val ok = (not(slotNeeded) or v1.h.id >= 0) and (not(headNeeded) or v2.h.id >= 0)
    if (not(ok)) {
      ok: false, tree: s, afterSlot: s,
      what: noteIf(true, "refused").union(noteIf(b.parent == hd.id and not(coll), "extensionRefused"))
        .union(noteIf(orphan, "orphanRefused"))
    } else {
      ok: true, tree: sb.exclude(del2), afterSlot: sa,
      what: noteIf(v1.h.id >= 0, "slotEviction")
        .union(noteIf(v2.h.id >= 0 or whole.h.id >= 0, "headEviction"))
        .union(noteIf(slotNeeded and v2.h.id >= 0, "doubleEviction"))
        .union(noteIf(whole.h.id >= 0, "wholeEviction"))
        .union(noteIf((v1.h.id >= 0 and v1.stored) or (v2.h.id >= 0 and v2.stored), "storedVictim"))
        .union(noteIf((v1.h.id >= 0 and not(v1.stored)) or (v2.h.id >= 0 and not(v2.stored)), "connectedVictim"))
        .union(noteIf(orphan and ((v1.h.id >= 0 and not(v1.stored)) or (v2.h.id >= 0 and not(v2.stored))), "eroded"))
        .union(noteIf(gone.exists(x => x.id == b.parent), "parentEvicted"))
        .union(noteIf(RULES.kin == 3 and v1.h.id >= 0 and v1.del == Set(v1.h)
          and branchOf(v1.h, s, hd).exists(x => x.parent == b.id), "tipTrimmed"))
        // A waiting branch may lose a block only when no unrelated one could.
        .union(noteIf(gone.exists(x => descends(x, b)) and heads(s).exists(h => {
          val del = evictable(h, s, hd, if (slotNeeded) SLOT else HEAD)
          h.id != hd.id and del != Set() and not(del.exists(x => x.id == b.parent)) and not(descends(h, b))
        }), "childEvicted"))
        .union(noteIf(headNeeded and not(tooMany), "needlessEviction"))
        // An own block may go only for a slot, and only when no foreign block
        // could: to an extension of the head, or in Collecting.
        .union(noteIf(ownAbove(gone, hd),
          if ((ownAbove(v2.del, hd) and not(coll and RULES.headOwn)) or (v1.h.id >= 0 and foreignLeft(s, hd, coll, m, b))) "ownEvicted"
          else if (coll) "ownCollect"
          else if (b.parent == hd.id or (RULES.yield == 2 and leads(b, s, hd))) "ownYielded" else "ownEvicted"))
        .union(noteIf(gone.exists(x => onChain(x, hd)), "activeEvicted"))
        .union(noteIf(gone.exists(x => x.id.in(m)), "markedEvicted"))
        .union(noteIf(gone != Set() and heads(s).exists(h => branchOf(h, s, hd).exists(x => x.creator == LOCAL)
          and evictable(h, s, hd, if (slotNeeded) SLOT else HEAD) != branchOf(h, s, hd)), "ownExempted"))
        .union(noteIf(coll and gone != Set(), "collectingEviction"))
    }
  }

  // The rebuild's bound on the tips (FR59 over the durable store `d`).
  pure def rebuilt(d: Set[Block], m: Set[int]): Set[Block] = {
    val top = markedTop(d, m)
    val t = if (RULES.rebuild >= 1) restartTree(d, m, top) else d
    val kept = keptTips(t, m)
    1.to(MAX_BLOCKS).fold(t, (acc, i) =>
      if (heads(acc).size() <= MAX_HEADS) acc
      else {
        val cs = heads(acc)
          .map(h => { h: h, del: branchOf(h, acc, GENESIS), stored: false })
          .filter(c => c.del != Set() and not(c.del.exists(x => x.id.in(kept))))
        val foreign = cs.filter(c => not(c.del.exists(x => x.creator == LOCAL)))
        // Own branches go last; the bound itself is hard.
        val from = if (RULES.rebuild >= 1 and RULES.own == 2 and foreign != Set()) foreign else cs
        // A branch FR2 cannot take goes first: it cannot be the old head.
        val open = from.filter(c => not(complete(c.h, acc)))
        val out = if (RULES.rebuild >= 5 and open != Set()) open else from
        acc.exclude(out.fold(NO_CAND, (w, c) => if (goesBefore(c, w, GENESIS, true)) c else w).del)
      })
  }

  // The blocks an FR5 deletion takes when the first pass over FR2's pick fails.
  pure def failingPick(tree0: Set[Block], m: Set[int]): Set[Block] = {
    val top = markedTop(tree0, m)
    val t = restartTree(tree0, m, top)
    val x = offender(restartPick(t, top), t, NONE)
    if (x.id < 0) Set() else t.filter(b => onChain(x, b))
  }

  // FR59 / Ready entry over `tree0` with marks `m`: FR2 (the head-mark rule
  // when the marked top is matured), the reclaim around the pick, the
  // comparison of the admissible heads. Returns the resumed head and the tree
  // around it.
  pure def enterReady(tree0: Set[Block], m: Set[int]): (Block, Set[Block]) = {
    val top = markedTop(tree0, m)
    val tree = restartTree(tree0, m, top)
    // FR5: a block that fails the pass goes with its descendants, and FR2
    // picks again, the marks kept (its chain was never the active one).
    val valid = 1.to(MAX_BLOCKS).fold(tree, (t, i) => {
      val x = offender(restartPick(t, top), t, NONE)
      if (x.id < 0) t else without(t, x)
    })
    val pick = restartPick(valid, top)
    val entered = reclaimed(valid, pick)
    val w = settled(entered, pick, heads(entered).map(h => h.id))
    (w.hd, reclaimed(w.tree, w.hd))
  }

  // Accepted on a young chain (F5 of Story 9.9): with the marked top below
  // W - 1 the bound on the tips keeps FR2's pick only. A pick that then fails
  // its pass has cost the old head its branch. Nothing is `final` yet.
  pure def youngAndBound(d: Set[Block], m: Set[int]): bool =
    BAD != Set() and MAX_HEADS < 99 and markedTop(d, m) + 1 < W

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
    collecting' = false,
    missing' = Set(), seen' = Set(),
  }

  // A new block of another node or, with `cr = LOCAL`, of this one.
  def newBlock(p: Block, v: int, sz: int, hs: int, cr: int): Block = {
    id: nextId, parent: p.id, seq: p.seq + 1, value: v, size: sz, hash: hs,
    creator: cr, cum: p.cum + v, path: p.path.union(Set((nextId, p.seq + 1)))
  }

  def mayCreate(p: Block, hs: int, cr: int): bool =
    nextId < MAX_BLOCKS and p.id >= 0 and created.forall(x => x.hash != hs)
      and (cr == LOCAL or created.filter(x => x.creator == cr and x.parent == p.id).size() < MAX_TWINS)

  // The freed slots a save may overwrite (`tree`: the blocks held then); -1
  // where an unused slot is left.
  def slotChoices(b: Block, held: Set[Block]): Set[int] =
    disk.filter(x => not(x.in(held)) and x.id != b.id).map(x => x.id)
      .union(if (disk.union(Set(b)).size() <= CAPACITY) Set(-1) else Set())

  // `b` arrives. A head extension is judged before its save and saved with
  // its mark; Stored blocks above it follow. Another block that connects a
  // branch which outranks the head and is admissible switches to it (FR22).
  // A head reached past the arriving block gets its mark afterwards. In
  // Collecting the block is only stored. `ow`: the slot overwritten, or -1.
  action arrive(b: Block, isNew: bool, ow: int): bool = {
    val base = if (collecting) GENESIS else activeHead
    val a = admit(store, base, collecting, marked, b)
    val extends = not(collecting) and b.parent == activeHead.id
    // The continuation, then one comparison over the heads `b` connected.
    val cont = if (extends) continued(a.tree, b)
      else { tree: a.tree, hd: base, cands: Set(), done: false, failed: 0 }
    val reached = heads(cont.tree).filter(h => (b.id, b.seq).in(h.path) and linked(h, cont.tree, cont.hd))
    val end = settled(cont.tree, cont.hd, reached.map(h => h.id))
    val moves = a.ok and not(collecting) and end.hd.id != activeHead.id
    val newHead = if (moves) end.hd else activeHead
    val newStore = if (collecting or not(a.ok)) a.tree else reclaimed(end.tree, newHead)
    val late = moves and (LATE or not(extends and newHead.id == b.id))
    // Where `b` would move the head if every block fitted.
    val room = store.union(Set(b))
    val aims = heads(room).filter(h => descends(h, b) and linked(h, room, base))
    val aim = fr21Best(if (extends) aims else aims.filter(h => admissible(h, base)))
    val wins = not(collecting) and aim.id >= 0 and (extends or outranks(aim, activeHead))
    all {
      not(clearing),
      not(pendingMark),
      not(store.exists(x => x.id == b.id)),
      // An own block without a slot is never sent (`Creation::Refused`), so
      // its refusal leaves no note either.
      a.ok or b.creator != LOCAL,
      // A head extension is judged before its save: a failing one is not kept.
      not(extends and b.hash.in(BAD)),
      // FR58 / FR60 intake: not W or more ahead, not out of the bound.
      collecting or (b.seq < activeHead.seq + W and b.in(reclaimed(store.union(Set(b)), activeHead))),
      if (a.ok) ow.in(slotChoices(b, a.afterSlot)) else ow == -1,
      disk' = if (a.ok) disk.filter(x => x.id != ow).union(Set(b)) else disk,
      store' = newStore,
      activeHead' = newHead,
      marked' = if (not(a.ok)) marked
        else marked.exclude(Set(b.id, ow)).union(if (extends and not(LATE)) Set(b.id) else Set()),
      pendingMark' = late,
      nextId' = if (isNew) nextId + 1 else nextId,
      finals' = if (late or collecting) finals else finals.union(finalsOf(newStore, newHead)),
      restartKeptWeight' = restartKeptWeight,
      created' = created.union(Set(b)),
      clearing' = clearing,
      collecting' = collecting,
      missing' = if (LOST == 3) missing.filter(i => newStore.exists(x => x.id == i))
        else if (a.ok) missing.exclude(Set(b.id)) else missing,
      seen' = seen.union(a.what).union(noteIf(wins and not(a.ok), "leadRefused"))
        .union(noteIf(wins and a.ok and newHead.id != aim.id, "leadTrimmed"))
        .union(noteIf(a.ok and not(collecting) and end.failed > 0, "switchFailed"))
        .union(noteIf(a.ok and not(collecting) and end.failed > 0 and end.hd.id != cont.hd.id, "retrySwitched"))
        .union(noteIf(a.ok and not(collecting) and end.failed > 1, "failedTwice")),
    }
  }

  action receiveBlock(p: Block, v: int, sz: int, hs: int, cr: int): bool = {
    val b = newBlock(p, v, sz, hs, cr)
    val held = admit(store, if (collecting) GENESIS else activeHead, collecting, marked, b)
    nondet ow = (if (held.ok) slotChoices(b, held.afterSlot) else Set(-1)).oneOf()
    all { mayCreate(p, hs, cr), ORPHANS or p.in(store), arrive(b, true, ow) }
  }

  // A block another node made and this one has not received yet.
  action elsewhere(p: Block, v: int, sz: int, hs: int, cr: int): bool = all {
    ORPHANS,
    mayCreate(p, hs, cr),
    created' = created.union(Set(newBlock(p, v, sz, hs, cr))),
    nextId' = nextId + 1,
    disk' = disk, store' = store, activeHead' = activeHead, marked' = marked,
    pendingMark' = pendingMark, finals' = finals, restartKeptWeight' = restartKeptWeight,
    clearing' = clearing, collecting' = collecting, missing' = missing, seen' = seen,
  }

  // A known block arrives, for the first time or again.
  action deliverBlock(b: Block): bool = {
    val held = admit(store, if (collecting) GENESIS else activeHead, collecting, marked, b)
    nondet ow = (if (held.ok) slotChoices(b, held.afterSlot) else Set(-1)).oneOf()
    all { ORPHANS, b.id > 0, arrive(b, false, ow) }
  }

  // The local node may sign on `p`: its head, or — DEC-200's sibling
  // (DEC-534) — the active block under another creator's open run that the
  // head still lies in. The only guard against a second child is the retained
  // tree (`holds_own_child`).
  def mayOwn(p: Block): bool = {
    val above = created.filter(x => onChain(x, activeHead) and x.seq > p.seq)
    OWN and not(collecting) and not(clearing) and onChain(p, activeHead)
      and not(store.exists(x => x.parent == p.id and x.creator == LOCAL))
      and (p.id == activeHead.id or (activeHead.seq <= p.seq + H
        and above.forall(x => x.creator != LOCAL and above.forall(y => y.creator == x.creator))))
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
    collecting' = collecting,
    missing' = missing, seen' = seen,
  }

  // A crash at any point, then FR59: rebuild from the durable store, FR2
  // picks a candidate, the Ready entry reclaims around it, compares the
  // remaining admissible heads and marks the resumed head.
  action restart = {
    val e = enterReady(rebuilt(disk, marked), marked)
    val unbound = if (RULES.rebuild >= 1) restartTree(disk, marked, markedTop(disk, marked)) else disk
    val resumed = e._1
    val resumedStore = e._2
    val failsMarked = WIPE_MARKED and failingPick(rebuilt(disk, marked), marked).exists(x => x.id.in(marked))
    all {
      resumed.id >= 0,
      not(failsMarked),
      disk' = disk,
      store' = resumedStore,
      activeHead' = resumed,
      marked' = marked.union(Set(resumed.id)),
      pendingMark' = false,
      nextId' = nextId,
      // A store that lost a block without a repair no longer yields the chain:
      // no guarantee is claimed across that restart (security model §1).
      finals' = (if (missing == Set()) finals else Set()).union(finalsOf(resumedStore, resumed)),
      // After a failed FR3 pass the old head is gone (FR5): nothing to keep.
      restartKeptWeight' = (clearing or missing != Set() or youngAndBound(disk, marked)
        or resumed.cum >= activeHead.cum),
      created' = created,
      // No durable phase marker: a restart mid-rewrite does not know it.
      clearing' = false,
      missing' = Set(),
      seen' = seen.union(noteIf(seen.contains("slotEviction") or seen.contains("headEviction"), "restartAfterEviction"))
        .union(noteIf(rebuilt(disk, marked) != unbound, "rebuildEviction"))
        .union(noteIf(unbound.exists(x => x.creator == LOCAL and not(x.in(rebuilt(disk, marked)))), "ownRebuilt")),
      collecting' = false,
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
      not(WIPE_MARKED) or pick.id.in(marked),
      disk' = disk.exclude(Set(pick)),
      store' = rebuilt(disk, marked).exclude(Set(pick)),
      activeHead' = activeHead,
      marked' = marked.exclude(Set(pick.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = Set(),
      restartKeptWeight' = true,
      created' = created,
      clearing' = true,
      collecting' = collecting,
      missing' = missing, seen' = seen,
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
      not(collecting),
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
      collecting' = collecting,
      missing' = missing, seen' = seen,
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
    collecting' = collecting,
    missing' = missing, seen' = seen,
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
      collecting' = false,
      missing' = missing, seen' = seen,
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
    collecting' = collecting,
    missing' = missing, seen' = seen,
  }

  action decay = {
    nondet x = marked.union(Set(-99)).oneOf()
    all { DECAY, x != -99, decayOf(x) }
  }

  // The node stays in Collecting over its retained tree, its marks kept
  // (DEC-485's persistent fault), and later enters Ready again.
  action stall = all {
    COLLECT, not(clearing), not(collecting), not(pendingMark),
    collecting' = true,
    disk' = disk, store' = store, activeHead' = activeHead, marked' = marked,
    pendingMark' = pendingMark, nextId' = nextId, finals' = finals,
    restartKeptWeight' = restartKeptWeight, created' = created, clearing' = clearing, missing' = missing, seen' = seen,
  }

  action reenter = {
    val e = enterReady(store, marked)
    all {
      collecting, not(clearing),
      LOST != 3 or missing == Set(),
      e._1.id >= 0,
      collecting' = false,
      disk' = disk,
      store' = e._2,
      activeHead' = e._1,
      marked' = marked.union(Set(e._1.id)),
      pendingMark' = false,
      nextId' = nextId,
      finals' = finals.union(finalsOf(e._2, e._1)),
      restartKeptWeight' = (restartKeptWeight and ((LOST == 2 and missing != Set()) or youngAndBound(disk, marked) or e._1.cum >= activeHead.cum)),
      created' = created,
      clearing' = clearing,
      missing' = if (LOST == 2) Set() else missing, seen' = seen,
    }
  }

  // DEC-320: the slot of `x` fails its integrity check; its bytes and its mark
  // are gone.
  action corruptOf(i: int): bool = {
    val x = byId(store, i)
    all {
      LOST > 0, not(clearing), not(collecting), not(pendingMark),
      x.id > 0, x.in(disk),
      disk' = disk.exclude(Set(x)),
      marked' = marked.exclude(Set(i)),
      missing' = if (LOST == 2 and not(onChain(x, activeHead))) missing else missing.union(Set(i)),
      store' = if (LOST <= 2) store.exclude(Set(x)) else store,
      collecting' = (LOST <= 2 and onChain(x, activeHead)),
      activeHead' = activeHead, pendingMark' = pendingMark, nextId' = nextId,
      finals' = if (LOST == 2 and onChain(x, activeHead)) Set() else finals,
      restartKeptWeight' = restartKeptWeight, created' = created, clearing' = clearing,
      seen' = seen.union(Set("corrupted")).union(noteIf(i == activeHead.id, "headCorrupted")),
    }
  }

  // A further slot fails while the node is in Collecting (scenarios only).
  action corruptMore(i: int): bool = {
    val x = byId(store, i)
    all {
      LOST == 2, collecting, not(clearing), x.id > 0, x.in(disk),
      disk' = disk.exclude(Set(x)), marked' = marked.exclude(Set(i)), store' = store.exclude(Set(x)),
      missing' = missing.union(Set(i)), collecting' = collecting, activeHead' = activeHead,
      pendingMark' = pendingMark, nextId' = nextId, finals' = finals, restartKeptWeight' = restartKeptWeight,
      created' = created, clearing' = clearing, seen' = seen,
    }
  }

  action corrupt = {
    nondet x = store.oneOf()
    corruptOf(x.id)
  }

  // The block arrives again by its hash and is written over its own slot.
  action repairOf(i: int): bool = {
    val x = byId(store, i)
    all {
      LOST == 3, i.in(missing), not(pendingMark), x.id > 0,
      disk' = disk.union(Set(x)),
      marked' = if (onChain(x, activeHead)) marked.union(Set(i)) else marked,
      missing' = missing.exclude(Set(i)),
      store' = store, collecting' = collecting,
      activeHead' = activeHead, pendingMark' = pendingMark, nextId' = nextId, finals' = finals,
      restartKeptWeight' = restartKeptWeight, created' = created, clearing' = clearing,
      seen' = seen.union(Set("repaired")),
    }
  }

  action repair = {
    nondet x = missing.union(Set(-99)).oneOf()
    repairOf(x)
  }

  // An extension of the head is saved, and only then its last check fails
  // (`commit_block` after `persist`): the block leaves the tree, its bytes
  // stay, with the mark if that went into the same write.
  action refusedAfterSave(v: int, hs: int): bool = {
    val b = newBlock(activeHead, v, 1, hs, 100 + hs)
    all {
      LATE or WIPE_MARKED, not(clearing), not(collecting), not(pendingMark), hs.in(BAD), mayCreate(activeHead, hs, 100 + hs),
      disk.size() < CAPACITY,
      disk' = disk.union(Set(b)),
      marked' = if (LATE) marked else marked.union(Set(b.id)),
      nextId' = nextId + 1, created' = created.union(Set(b)),
      missing' = missing, store' = store, collecting' = collecting, activeHead' = activeHead,
      pendingMark' = pendingMark, finals' = finals, restartKeptWeight' = restartKeptWeight,
      clearing' = clearing, seen' = seen.union(Set("refusedAfterSave")),
    }
  }

  action refuseLate = {
    nondet v = VALUES.oneOf()
    nondet hs = freeHashes.oneOf()
    refusedAfterSave(v, hs)
  }

  // Random parents stay near the head: older ones are refused at intake.
  def parents: Set[Block] =
    (if (ORPHANS) created else store).filter(p => p.seq >= activeHead.seq - H - 1 and p.seq < activeHead.seq + W)
  def freeHashes: Set[int] = HASHES.filter(h => created.forall(x => x.hash != h))

  action receive = {
    nondet p = parents.oneOf()
    nondet v = VALUES.oneOf()
    nondet sz = SIZES.oneOf()
    nondet hs = freeHashes.oneOf()
    nondet cr = CREATORS.oneOf()
    receiveBlock(p, v, sz, hs, cr)
  }

  action hide = {
    nondet p = parents.oneOf()
    nondet v = VALUES.oneOf()
    nondet hs = freeHashes.oneOf()
    nondet cr = CREATORS.oneOf()
    elsewhere(p, v, 1, hs, cr)
  }

  action deliver = {
    nondet b = created.filter(x => not(x.in(store)) and (x.seq > activeHead.seq - H or x.id.in(missing))).union(Set(NONE)).oneOf()
    deliverBlock(b)
  }

  action sign = {
    nondet p = store.filter(x => mayOwn(x)).union(Set(NONE)).oneOf()
    nondet v = VALUES.oneOf()
    nondet hs = freeHashes.oneOf()
    all { p.id >= 0, receiveBlock(p, v, 1, hs, LOCAL) }
  }

  action step = any {
    receive, hide, deliver, sign, mark, restart, restartFail, restoreFail, clearMark, reacquire, decay, stall, reenter,
    corrupt, repair, refuseLate
  }

  // ---- properties (security model §2–§3) ----

  // Local finality: a block once reported `final` stays on the active chain.
  val localFinality: bool = finals.forall(f => activeHead.path.exists(p => p._1 == f))

  // A restart never resumes on a lighter branch than the one it left (AR-029).
  val restartKeepsWeight: bool = restartKeptWeight

  // No admissible connected head is heavier than the active head (FR21 ranks
  // no other). An observation where `BAD` holds blocks and `RETRY` is below 2:
  // FR22 compares only the branch a trigger names.
  val noHeavierHead: bool =
    heads(store).filter(h => admissible(h, activeHead) and linked(h, store, activeHead))
      .forall(h => h.cum <= activeHead.cum)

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
    not(matured(activeHead)) or pendingMark or clearing or collecting or missing != Set() or markedTop(disk, marked) == activeHead.seq

  val safety: bool = localFinality and restartKeepsWeight and finalNeverDisputed

  // ---- eviction properties (Story 9.8) ----

  // Both bounds hold, so one eviction per full table made the room.
  val singleEvictionAdmits: bool =
    store.size() <= CAPACITY and disk.size() <= CAPACITY and heads(store).size() <= MAX_HEADS
  // The window of the active chain is held without a gap.
  val evictKeepsActivePath: bool =
    not(seen.contains("activeEvicted")) and (collecting or clearing
      or activeHead.path.forall(p => p._2 <= activeHead.seq - W or store.exists(x => x.id == p._1)))
  val evictKeepsOwn: bool = not(seen.contains("ownEvicted"))
  // The local node never signs two children of one parent (FR70).
  val noSelfTwin: bool = created.forall(x => x.creator != LOCAL
    or created.forall(y => y.id == x.id or y.creator != LOCAL or y.parent != x.parent))
  // The same, but for the accepted residual: the node lost an own block for a
  // slot in Collecting or to the restart's bound on the tips (DEC-563).
  val noSelfTwinButLost: bool = noSelfTwin or seen.contains("ownCollect") or seen.contains("ownRebuilt")
  // A block on the active head always finds a slot; else `S_head` stands
  // still, and with it the FR58 reclaim that would free one.
  val headExtensionAdmits: bool = not(seen.contains("extensionRefused")) and (
    collecting or clearing or store.size() < CAPACITY
      or victim(store, activeHead, false, marked, SLOT, { ...NONE, parent: activeHead.id,
           seq: activeHead.seq + 1, path: activeHead.path.union(Set((-1, activeHead.seq + 1))) }).h.id >= 0)
  // An eviction never deletes the arriving block's parent, nor a block of a
  // branch that waited for it while an unrelated branch could go; and no
  // branch goes when no tip was added. The parent and the tip-count notes
  // cannot fire under the ratified rules, which test the same conditions:
  // they detect the variants (`evictKin0`, `evictMergeLate`).
  val noKinEvicted: bool = not(seen.contains("parentEvicted")) and not(seen.contains("childEvicted"))
  val noNeedlessEviction: bool = not(seen.contains("needlessEviction"))
  // A Stored arrival takes no Connected branch.
  val noErosion: bool = not(seen.contains("eroded"))
  // No block that would move the active head, itself or by the branch that
  // waits for it, is refused; and none loses the winning tip to the trimming.
  val noLeadRefused: bool = not(seen.contains("leadRefused"))
  val noLeadTrimmed: bool = not(seen.contains("leadTrimmed"))
  val noOrphanRefused: bool = not(seen.contains("orphanRefused"))

  val evictionSafety: bool = safety and markedTopIsHead and singleEvictionAdmits and evictKeepsActivePath

  // The ratified rule set. `noLeadRefused` is not in it: it also needs room for
  // the rival beside the node's own exempt branches, which no table size
  // guarantees.
  val evictionRules: bool = evictionSafety and evictKeepsOwn and noSelfTwinButLost and headExtensionAdmits
    and noKinEvicted and noNeedlessEviction

  // Witnesses (`--witnesses`): an instance must reach the cases it is meant for.
  // Story 9.7: with every switch failure judged, no admissible side head is
  // heavier than the active one after an admission.
  val retryRules: bool = safety and markedTopIsHead and noHeavierHead
  // Story 9.9.
  val markRules: bool = safety and markedTopIsHead
  val sawMaturedFork: bool = markedTop(disk, marked) + 1 >= W and heads(store).size() > 1
  val sawFinal: bool = finals.size() > 1
  val sawBack: bool = seen.contains("corrupted") and not(collecting) and finals.size() > 1
  val sawRepaired: bool = seen.contains("repaired")
  val sawHeadCorrupted: bool = seen.contains("headCorrupted")
  val sawRefusedAfterSave: bool = seen.contains("refusedAfterSave")
  val sawSwitchFailed: bool = seen.contains("switchFailed")
  val sawRetrySwitched: bool = seen.contains("retrySwitched")
  val sawFailedTwice: bool = seen.contains("failedTwice")

  val sawSlotEviction: bool = seen.contains("slotEviction")
  val sawTipTrimmed: bool = seen.contains("tipTrimmed")
  val sawHeadEviction: bool = seen.contains("headEviction")
  val sawStoredVictim: bool = seen.contains("storedVictim")
  val sawConnectedVictim: bool = seen.contains("connectedVictim")
  val sawMarkedEvicted: bool = seen.contains("markedEvicted")
  val noDoubleEviction: bool = not(seen.contains("doubleEviction"))
  val sawWholeEviction: bool = seen.contains("wholeEviction")
  val sawOwnExempted: bool = seen.contains("ownExempted")
  val sawRefusal: bool = seen.contains("refused")
  val sawRestartAfterEviction: bool = seen.contains("restartAfterEviction")
  val sawRebuildEviction: bool = seen.contains("rebuildEviction")
  val sawOwnYielded: bool = seen.contains("ownYielded")
  val sawCollectingEviction: bool = seen.contains("collectingEviction")
  val sawOwnCollect: bool = seen.contains("ownCollect")
  val sawOwnRebuilt: bool = seen.contains("ownRebuilt")

  // ---- scenarios ----

  // Scenarios fill unused slots first, then the freed one of the oldest block.
  def firstSlot(b: Block): int = {
    val a = admit(store, if (collecting) GENESIS else activeHead, collecting, marked, b)
    val c = if (a.ok) slotChoices(b, a.afterSlot) else Set(-1)
    c.fold(MAX_BLOCKS, (m, i) => if (i < m) i else m)
  }
  def holds(i: int): bool = store.exists(b => b.id == i)

  // A block by a creator of its own (never a twin).
  action receiveOn(pid: int, v: int, sz: int, hs: int): bool =
    receiveBy(pid, v, sz, hs, 100 + hs)

  action receiveBy(pid: int, v: int, sz: int, hs: int, cr: int): bool = {
    val b = newBlock(byId(created, pid), v, sz, hs, cr)
    all { mayCreate(byId(created, pid), hs, cr), arrive(b, true, firstSlot(b)) }
  }

  // The local node signs on `pid`.
  action signOn(pid: int, v: int, hs: int): bool =
    all { mayOwn(byId(store, pid)), receiveBy(pid, v, 1, hs, LOCAL) }
  // Another node makes a block; it arrives later, or again.
  action hideBy(pid: int, v: int, hs: int, cr: int): bool = elsewhere(byId(created, pid), v, 1, hs, cr)
  action hideOn(pid: int, v: int, hs: int): bool = hideBy(pid, v, hs, 100 + hs)
  action deliverId(i: int): bool = all { ORPHANS, arrive(byId(created, i), false, firstSlot(byId(created, i))) }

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

  // The same, each head marked at the end of its call (Story 9.9).
  run shorterHeavierLateSetup =
    init
      .then(receiveOn(0, 0, 2, 9)).then(mark)
      .then(receiveOn(1, 0, 1, 3)).then(mark)
      .then(receiveOn(2, 0, 1, 5)).then(mark)
      .then(receiveOn(1, 1, 1, 4))
      .expect(activeHead.id == 3 and finals == Set(0, 1))

  // Two branches marked at the marked top: the old #3 and the head #5. #7's
  // sibling #6 is invalid and the heaviest; its bytes stay (Story 9.9).
  run twoMarkedTopsSetup =
    init
      .then(receiveOn(0, 0, 1, 9)).then(mark)
      .then(receiveOn(1, 0, 1, 6)).then(mark)
      .then(receiveOn(2, 1, 1, 3)).then(mark)
      .then(receiveOn(1, 1, 1, 5))
      .then(receiveOn(4, 1, 1, 7)).then(mark)
      .then(receiveOn(4, 2, 1, 11))
      .then(receiveOn(4, 0, 1, 8))
      .expect(activeHead.id == 5 and Set(3, 5).subseteq(marked) and not(holds(6)))

  // A switch to the heavier #8, and a crash before its mark. Its sibling #5
  // is invalid and the heaviest, its bytes stay; #7 waits for the missing #6.
  run lateMarkSetup =
    init
      .then(receiveOn(0, 0, 1, 9)).then(mark)
      .then(receiveOn(1, 0, 1, 6)).then(mark)
      .then(receiveOn(2, 0, 1, 3)).then(mark)
      .then(receiveOn(1, 1, 1, 5))
      .then(receiveOn(4, 2, 1, 11))
      .then(hideOn(3, 0, 20)).then(hideOn(6, 0, 21)).then(deliverId(7))
      .then(receiveOn(4, 1, 1, 7))
      .expect(activeHead.id == 8 and not(8.in(marked)) and not(holds(5)))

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

  action receiveInto(pid: int, v: int, hs: int, ow: int): bool =
    arrive(newBlock(byId(created, pid), v, 1, hs, 100 + hs), true, ow)

  // ---- switch-retry scenarios (Story 9.7; `BAD` holds 11..14) ----

  // The active chain #0..#2 (worth 2); #3 on #0 is missing and two branches
  // wait for it: #4 #5 (worth 4, #5 fails Tier 3) and #6 (worth 3, valid).
  run twoHeadsSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2))
      .then(hideOn(0, 1, 3)).then(hideOn(3, 0, 4)).then(hideOn(4, 3, 11)).then(hideOn(3, 2, 5))
      .then(deliverId(4)).then(deliverId(5)).then(deliverId(6))
      .expect(activeHead.id == 2)
      .then(deliverId(3))

  // One branch waits: #4 (worth 3 with #3) valid, #5 on it fails.
  run prefixSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2))
      .then(hideOn(0, 1, 3)).then(hideOn(3, 2, 4)).then(hideOn(4, 2, 11))
      .then(deliverId(4)).then(deliverId(5))
      .expect(activeHead.id == 2)
      .then(deliverId(3))

  // The matured chain of `shorterHeavierSetup` (head #3, #0 and #1 final, the
  // heavier but shorter #4); #5 on #4 fails Tier 3: the switch to it fails and
  // it goes, but its bytes stay in the store.
  run invalidRivalSetup =
    shorterHeavierSetup.then(receiveOn(4, 1, 1, 11))
      .expect(activeHead.id == 3 and not(holds(5)) and disk.exists(b => b.id == 5))

  // ---- eviction scenarios (W = 4, H = 2; `CAPACITY` 8, `MAX_HEADS` 3) ----

  // The active chain #0..#5, each block worth 1: `W + H` blocks.
  run chainOfSix =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(receiveOn(3, 1, 1, 4)).then(receiveOn(4, 1, 1, 5)).expect(activeHead.id == 5)

  // Story 9.6: two fragments of two blocks, #5 #6 and #8 #9 (each lacks its
  // parent, #4 and #7), fill both tables beside #0..#3; #10 on #2 needs a slot
  // and a head entry.
  run bothFullSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(hideOn(3, 0, 4)).then(hideOn(4, 0, 5)).then(hideOn(5, 0, 6))
      .then(hideOn(3, 0, 7)).then(hideOn(7, 0, 8)).then(hideOn(8, 0, 9))
      .then(deliverId(5)).then(deliverId(6)).then(deliverId(8)).then(deliverId(9))
      .then(receiveOn(2, 0, 1, 10))

  // Q1: the own sibling #2 of the active #1, then a fourth tip.
  run ownSiblingSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(signOn(0, 0, 2)).then(receiveOn(0, 1, 1, 3)).then(receiveOn(0, 1, 1, 4))

  // Q2: two side branches, #7 the lighter; #8 on #7 makes it the heaviest.
  run extendVictimSetup =
    chainOfSix.then(receiveOn(4, 0, 1, 6)).then(receiveOn(3, 0, 1, 7)).then(receiveOn(7, 3, 1, 8))

  // Q2: #8 (seq 7) waits for #7 (seq 6), which extends the head; #6 is a side
  // branch.
  run waitingChildSetup =
    chainOfSix.then(receiveOn(4, 0, 1, 6)).then(hideOn(5, 1, 7)).then(hideOn(7, 1, 8))
      .then(deliverId(8)).then(deliverId(7))

  // Q3: two Connected side branches, then an orphan (seq 3) for a full table.
  run orphanSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(0, 0, 1, 2)).then(receiveOn(0, 0, 1, 3))
      .then(hideOn(1, 1, 4)).then(hideOn(4, 1, 5)).then(deliverId(5))

  // Q4: the own #5 lost to #6; the foreign #7 extends it. #8 needs a slot.
  run extendedOwnSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(receiveOn(3, 1, 1, 4)).then(signOn(4, 0, 5)).then(receiveOn(4, 1, 1, 6)).then(mark)
      .then(receiveOn(5, 0, 1, 7)).expect(activeHead.id == 6 and store.size() == 8)
      .then(receiveOn(4, 0, 1, 8))

  // Q5: the own #5, #6 lost to #7, #8 and fill the `H` spare slots.
  run ownFillsSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(receiveOn(3, 1, 1, 4)).then(signOn(4, 0, 5)).then(signOn(5, 0, 6))
      .then(receiveOn(4, 1, 1, 7)).then(receiveOn(7, 0, 1, 8)).then(mark)
      .expect(activeHead.id == 8 and store.size() == 8)
      .then(receiveOn(8, 1, 1, 9))

  // Q6: the matured chain #0..#3 (#0, #1 `final`); orphans #5, #6, #7 on the
  // missing #4. The table holds two of them, the store all three.
  run manyTipsSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(hideOn(3, 1, 4)).then(hideOn(4, 1, 5)).then(hideOn(4, 1, 6)).then(hideOn(4, 1, 7))
      .then(deliverId(5)).then(deliverId(6)).then(deliverId(7))
      .expect(activeHead.id == 3 and heads(store).size() == 3 and heads(disk).size() == 4)

  // Q6: the same on a young chain, with a crash after the switch to #6 and
  // before its mark.
  run unmarkedHeadSetup =
    init.then(receiveOn(0, 0, 1, 5)).then(hideOn(1, 0, 6)).then(hideOn(2, 0, 7)).then(hideOn(2, 0, 8)).then(hideOn(2, 0, 9))
      .then(deliverId(3)).then(deliverId(4)).then(deliverId(5)).then(receiveOn(0, 1, 1, 1))
      .expect(activeHead.id == 6 and pendingMark)

  // Q7: a side branch of `H` blocks, forked at the bound, fills the spare
  // slots; #8 makes it the heavier one.
  run lastBlockSetup =
    chainOfSix.then(receiveOn(3, 1, 1, 6)).then(receiveOn(6, 0, 1, 7)).then(receiveOn(7, 3, 1, 8))

  // Q5: two blocks wait for #6, which extends the full active chain; nothing
  // else can go.
  run onlyChildrenSetup =
    chainOfSix.then(hideOn(5, 1, 6)).then(hideOn(6, 1, 7)).then(hideOn(6, 1, 8))
      .then(deliverId(7)).then(deliverId(8)).expect(store.size() == 8).then(deliverId(6))

  // Q5: a full table with the own #4 on #1 and #7 on the active #2; #8 on #3
  // makes a rival branch win; #3 and #8 are one creator's run (DEC-200).
  run rivalSetup =
    init.then(receiveOn(0, 0, 1, 9)).then(receiveOn(1, 0, 1, 6)).then(receiveBy(1, 0, 1, 8, 7)).then(signOn(1, 1, 4)).then(mark)
      .then(receiveOn(2, 3, 1, 11)).then(mark).then(receiveOn(3, 0, 1, 12)).then(signOn(2, 1, 13))
      .expect(activeHead.id == 5 and holds(4) and store.size() == 8)
      .then(receiveBy(3, 4, 1, 5, 7))

  // Q3: two connected side branches, #6 and #7, fill the table; a fragment on
  // the missing #8 grows by one block at a time.
  run fragmentSetup =
    chainOfSix.then(receiveOn(4, 0, 1, 6)).then(receiveOn(3, 0, 1, 7)).then(hideOn(5, 1, 8))
      .then(hideOn(8, 0, 9)).then(hideOn(9, 0, 10))
      .then(deliverId(9))

  // Q7: after a split. The node's side made two blocks since #3, the other
  // side three of the same value: #6, #7, #8. The node hears the tip first and
  // asks for its ancestors one by one.
  run splitSetup =
    chainOfSix.then(hideOn(3, 1, 6)).then(hideOn(6, 1, 7)).then(hideOn(7, 1, 8))
      .then(deliverId(8)).then(deliverId(7)).expect(holds(7) and holds(8)).then(deliverId(6))

  // Q7: a longer rival. The node made one block since #3, the other side four:
  // #5 to #8. The node has three spare slots.
  run longRivalSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3)).then(receiveOn(3, 1, 1, 4))
      .then(hideOn(3, 1, 5)).then(hideOn(5, 1, 6)).then(hideOn(6, 1, 7)).then(hideOn(7, 1, 8))
      .then(deliverId(8)).then(deliverId(7)).then(deliverId(6)).expect(activeHead.id == 4 and store.size() == 8)
      .then(deliverId(5))

  // RD1: head #3 at the marked top; the own #4 is heavier but shorter; #5
  // fills the head table. #6 wins, and the crash comes before its mark.
  run markLostSetup =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveBy(1, 0, 1, 2, 7)).then(receiveBy(2, 0, 1, 3, 7)).then(signOn(1, 2, 4))
      .expect(activeHead.id == 3 and finals == Set(0, 1))
      .then(receiveOn(2, 0, 1, 9)).then(receiveOn(2, 1, 1, 5)).expect(activeHead.id == 6 and pendingMark and heads(disk).size() == 4)

  // RD1 with `W = 5`, `H = 3`: head #4 at the marked top, the own #5 on #1
  // heavier but shorter; #7 wins, and the crash comes before its mark.
  run markLostH3Setup =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveBy(1, 0, 1, 2, 7)).then(receiveBy(2, 0, 1, 3, 7)).then(receiveBy(3, 0, 1, 4, 7))
      .then(signOn(1, 2, 5)).expect(activeHead.id == 4 and finals == Set(0, 1))
      .then(receiveOn(3, 0, 1, 9)).then(receiveOn(3, 1, 1, 6)).expect(activeHead.id == 7 and pendingMark and heads(disk).size() == 4)

  // RD1 in Collecting: foreign blocks fill the head table beside the marked
  // #3; #7 is heavier but shorter.
  run markLostCollectSetup =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveOn(1, 0, 1, 2)).then(receiveOn(2, 0, 1, 3))
      .expect(activeHead.id == 3 and finals == Set(0, 1)).then(stall)
      .then(receiveOn(2, 1, 1, 5)).then(receiveOn(2, 0, 1, 9)).then(receiveOn(2, 0, 1, 10))
      .then(receiveOn(1, 3, 1, 4)).then(reenter)

  // RD2: the rival chain #6..#10 on #3, requested backwards from #9; #7 trims
  // #9 off the fragment.
  run growingRivalSetup =
    chainOfSix.then(hideOn(3, 1, 6)).then(hideOn(6, 1, 7)).then(hideOn(7, 1, 8)).then(hideOn(8, 1, 9)).then(hideOn(9, 1, 10))
      .then(deliverId(9)).then(deliverId(8)).then(deliverId(7)).expect(holds(7) and holds(8) and not(holds(9)))

  // RD7: #7 extends the head; #9 and the lighter #10 share #8, which waits
  // for it. #6 is an unrelated side branch.
  run forkedFragmentSetup =
    chainOfSix.then(receiveOn(4, 0, 1, 6)).then(hideOn(5, 1, 7)).then(hideOn(7, 1, 8)).then(hideOn(8, 1, 9)).then(hideOn(8, 0, 10))
      .then(deliverId(8)).then(deliverId(9)).then(deliverId(10)).expect(store.size() == 10).then(deliverId(7))

  // RD5: a short Collecting; the own #2 on #0 and #4 on #1 fill the head table
  // beside the head #3, and one foreign orphan needs an entry.
  run ownCollectSetup =
    init.then(receiveBy(0, 1, 1, 1, 7)).then(signOn(0, 0, 2)).then(receiveBy(1, 1, 1, 3, 7)).then(signOn(1, 0, 4))
      .expect(heads(store).size() == 3).then(hideOn(3, 1, 5)).then(hideOn(5, 1, 6)).then(stall).then(deliverId(6))

  // RD5: the own #7 on #5 and the own #3, #4 fill the table with the head #6's
  // chain; in Collecting #8 on #4 needs a slot.
  run ownSlotCollectSetup =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveOn(1, 2, 1, 2)).then(signOn(2, 0, 3)).then(signOn(3, 0, 4))
      .then(receiveOn(2, 2, 1, 5)).then(receiveOn(5, 1, 1, 6)).then(mark).then(signOn(5, 0, 7))
      .expect(activeHead.id == 6 and store.size() == 8).then(hideOn(4, 0, 8)).then(stall).then(deliverId(8))

  // Q7 at `W + 3·H`: the rival #6..#10 on #3 has one block more than fits.
  run longRivalRoomSetup =
    chainOfSix.then(hideOn(3, 1, 6)).then(hideOn(6, 1, 7)).then(hideOn(7, 1, 8)).then(hideOn(8, 1, 9)).then(hideOn(9, 1, 10))
      .then(deliverId(10)).then(deliverId(9)).then(deliverId(8)).then(deliverId(7)).expect(store.size() == 10).then(deliverId(6))

  // D17: #4 waits for #3; the head table is full when #3 arrives.
  run reverseArrivalSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(0, 0, 1, 2)).then(hideOn(0, 0, 3)).then(hideOn(3, 0, 4))
      .then(deliverId(4)).expect(heads(store).size() == 3).then(deliverId(3))

  // Q6 in Collecting: the matured chain #0..#3 and orphans on the missing #4;
  // #9 needs a slot. The node then enters Ready again.
  run collectingSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3))
      .then(hideOn(3, 1, 4)).then(hideOn(4, 1, 5)).then(hideOn(4, 1, 6)).then(hideOn(4, 1, 7))
      .then(hideOn(4, 1, 8)).then(hideOn(4, 1, 9)).then(stall)
      .then(deliverId(5)).then(deliverId(6)).then(deliverId(7)).then(deliverId(8)).then(deliverId(9))
      .expect(sawCollectingEviction).then(reenter)

  // AR-009: an orphan at 3 and a farther one at 4; #6 needs a head entry.
  run farOrphanSetup =
    init.then(receiveOn(0, 1, 1, 1)).then(hideOn(1, 0, 2)).then(hideOn(2, 0, 3)).then(hideOn(2, 0, 4))
      .then(hideOn(4, 0, 5)).then(deliverId(3)).then(deliverId(5)).then(receiveOn(0, 1, 1, 6))
}

// FR2 before DEC-464: the model must reproduce AR-029.
module blocktreeHighestTip {
  import blocktree(FR2_RULE = 0, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run ar029Test = ar029Setup.then(restart).expect(activeHead.id == 5 and not(restartKeepsWeight))
}

// DEC-464 as built: the FR21 order over the whole durable tree.
module blocktreeRanked {
  import blocktree(FR2_RULE = 1, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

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
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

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
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 12, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// The 9.7 restart cases, without twins. DEC-469 as decided: a fall-back
// rewrites the marks slot by slot, then re-acquires by DEC-464.
module blocktreeFallback {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = true, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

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
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run restoreKeepTest = shorterHeavierSetup.then(restoreFail).expect(activeHead.id == 3 and safety)
}

// A lost mark: losing the head's mark lowers the marked top below S_head.
module blocktreeDecay {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 1, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = true, DECAY = true, W = 4, H = 2, MAX_BLOCKS = 10, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = false, OWN = false, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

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

// ---- Story 9.8: eviction ----

// Only the block table binds.
module evictSlots {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run extendVictimTest = extendVictimSetup.expect(activeHead.id == 8 and not(holds(6)) and noKinEvicted)
  run waitingChildTest = waitingChildSetup.expect(activeHead.id == 8 and not(holds(6)) and noKinEvicted)
  run extendedOwnTest = extendedOwnSetup.expect(holds(5) and not(holds(7)) and holds(8) and evictKeepsOwn)
  // The own branch yields; the same step would have reclaimed it.
  run ownFillsTest = ownFillsSetup.expect(activeHead.id == 9 and not(holds(5)) and sawOwnYielded and noSelfTwin)
  // Q7: with `W + 2·H` slots the heavier branch cannot be completed, and the
  // next block of the active chain puts it out of the bound for good.
  run lastBlockRefusedTest =
    lastBlockSetup.expect(activeHead.id == 5 and not(noLeadRefused))
      .then(receiveOn(5, 0, 1, 9)).expect(activeHead.id == 9 and not(holds(6)))
  run onlyChildrenTest =
    onlyChildrenSetup.expect(holds(6) and activeHead.id.in(Set(7, 8)) and noKinEvicted and headExtensionAdmits)
  run rivalTest = rivalSetup.expect(activeHead.id == 5 and holds(4) and not(noLeadRefused) and noSelfTwin)
  // Each block of the fragment takes a side branch; the missing #8 connects
  // it.
  run fragmentTest =
    fragmentSetup.expect(holds(9) and holds(6) != holds(7))
      .then(deliverId(10)).expect(holds(9) and holds(10) and not(holds(6)) and not(holds(7)))
      .then(deliverId(8)).expect(holds(8) and activeHead.seq >= 6)
  // An unrelated extension takes the fragment's tip only (RD2).
  run fragmentTipTest =
    fragmentSetup.then(deliverId(10)).then(receiveOn(5, 0, 1, 12)).expect(activeHead.id == 11 and holds(9) and not(holds(10)))
  // RD2: the rival's new block #10 takes #8, not the fragment; the recovery
  // goes on. Without the new block the fragment stays as well.
  run growingRivalTest =
    growingRivalSetup.then(deliverId(10)).expect(holds(10) and holds(7) and not(holds(8))).then(deliverId(6)).expect(holds(6) and holds(7))
  run steadyRivalTest = growingRivalSetup.then(deliverId(6)).expect(holds(6) and holds(7))
  // #8 goes for #6; the two blocks that fit only equal the node's own two.
  run splitTest = splitSetup.expect(activeHead.id == 5 and holds(6) and holds(7) and not(holds(8)))
  // #8 goes for #5, the rival connects and wins, and #8 arrives again.
  run longRivalTest = longRivalSetup.expect(activeHead.id == 7).then(mark).then(deliverId(8)).expect(activeHead.id == 8)
}

// RD2: a Stored branch goes whole, as an ordinary victim.
module evictWholeStored {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: false, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The rival's new block takes the half-collected fragment.
  run growingRivalTest = growingRivalSetup.then(deliverId(10)).expect(holds(10) and not(holds(7)) and not(holds(8)))
  run steadyRivalTest = growingRivalSetup.then(deliverId(6)).expect(holds(6) and holds(7))
}

// Q7: the whole waiting branch goes, and only for a block that would become
// the active head.
module evictWholeChild {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 2, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The four blocks of the longer rival never fit: the node stays on #4.
  run longRivalTest = longRivalSetup.expect(activeHead.id == 4 and not(holds(5)))
}

// Only `chain_heads` binds.
module evictHeads {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The own #2 ranks lowest and stays; #3 goes. A second child is refused.
  run ownSiblingTest = ownSiblingSetup.expect(holds(2) and not(holds(3))).then(signOn(0, 1, 5)).fail()
  run orphanTakesConnectedTest = orphanSetup.expect(holds(5) and not(holds(2)) and not(noErosion))
  run manyTipsTest = manyTipsSetup.then(restart).expect(activeHead.id == 3 and evictionSafety)
  run unmarkedHeadTest = unmarkedHeadSetup.then(restart).expect(activeHead.id == 6 and evictionSafety)
  run reverseArrivalTest = reverseArrivalSetup.expect(holds(2) and holds(4) and noNeedlessEviction and noKinEvicted)
  run markLostTest = markLostSetup.then(restart).expect(activeHead.id == 6 and holds(3) and evictionSafety)

  // AR-030 with an eviction: the heavier but shorter #4 is evicted, its bytes
  // stay, and the restart re-admits it; the node stays on #3.
  run readmittedTest =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveOn(1, 0, 1, 2)).then(receiveOn(2, 0, 1, 3))
      .then(receiveOn(1, 3, 1, 4)).then(receiveOn(1, 4, 1, 5)).then(receiveOn(1, 5, 1, 6))
      .expect(activeHead.id == 3 and not(holds(4)))
      .then(restart).expect(activeHead.id == 3 and evictionSafety)

  // The marked #1 loses to #2 and is evicted; its slot, then its mark, go.
  run markedEvictedTest =
    init.then(receiveOn(0, 0, 1, 1)).then(receiveOn(0, 1, 1, 2)).then(mark)
      .then(receiveOn(0, 1, 1, 9)).then(receiveOn(0, 1, 1, 10))
      .expect(not(holds(1)) and marked == Set(0, 1, 2))
      .then(restart).expect(activeHead.id == 2 and evictionSafety)
      .then(receiveInto(2, 0, 11, -1)).then(receiveInto(5, 0, 12, 1))
      .expect(marked == Set(0, 2, 5, 6))
      .then(restart).expect(activeHead.id == 6 and evictionSafety)

  // The twin #2 of #1 is evicted; the restart does not bring the conflict
  // back below the `final` #1.
  run twinEvictedTest =
    init.then(receiveBy(0, 1, 1, 1, 7)).then(receiveBy(0, 0, 1, 2, 7))
      .then(receiveOn(0, 1, 1, 3)).then(receiveOn(0, 1, 1, 4)).expect(not(holds(2)))
      .then(receiveOn(1, 0, 1, 5)).then(receiveOn(5, 0, 1, 6)).expect(finals.contains(1))
      .then(restart).expect(activeHead.id == 6 and evictionSafety)
  run farOrphanTest = farOrphanSetup.expect(holds(3) and not(holds(5)))
  // Q4: two foreign blocks on the own #2 share it, so one of them may go for a
  // head entry; the last one stays, because its removal frees no entry.
  run ownForkTest =
    init.then(receiveOn(0, 1, 1, 1)).then(signOn(0, 0, 2)).then(receiveOn(2, 0, 1, 3)).then(receiveOn(2, 0, 1, 4))
      .expect(heads(store).size() == 3)
      .then(receiveOn(0, 1, 1, 5)).expect(holds(2) and holds(5) and store.filter(x => x.parent == 2).size() == 1)
      .then(receiveOn(0, 1, 1, 6)).expect(holds(2) and holds(6) and not(holds(5)) and store.filter(x => x.parent == 2).size() == 1)
}

// Only `chain_heads` binds, with the fall-backs: the FR3 pass over the pick #6
// fails, and the old head #3 is still there (RD4).
module evictHeadsFail {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run passFailsTest = markLostSetup.then(restartFail).expect(holds(3) and not(holds(6)) and heads(store).size() <= MAX_HEADS)
}

// Both bind.
module evictBoth {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // One eviction for both tables: the fragment #5 #6 goes, #8 #9 stays.
  run bothFullTest = bothFullSetup.expect(
    holds(10) and not(holds(5)) and not(holds(6)) and holds(8) and holds(9) and noDoubleEviction)
}

// Story 9.6: a victim for each table (DEC-564 before DEC-566). #6 goes for the
// slot, then the whole other fragment for the entry.
module evictTwice {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: false }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run bothFullTest = bothFullSetup.expect(
    holds(10) and holds(5) and not(holds(6)) and not(holds(8)) and not(holds(9)) and not(noDoubleEviction))
}

// Both bind, the protocol's smallest `H`.
module evictBothH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 3, MAX_BLOCKS = 16, CAPACITY = 10, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// Q7: one slot more than `W + 2·H`: room for a rival of `H + 1` blocks only.
module evictRoom {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 9, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run lastBlockFitsTest = lastBlockSetup.expect(activeHead.id == 8 and noLeadRefused)
  run splitTest = splitSetup.expect(activeHead.id == 8)
}

// Q7: `W + 3·H` slots. A rival branch forks at the `H` bound and may run to
// `H` above the head: `2·H` blocks beside the `W + H` of the active chain.
module evictRoom3H {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 10, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run splitTest = splitSetup.expect(activeHead.id == 8 and noLeadRefused)
  run lastBlockTest = lastBlockSetup.expect(activeHead.id == 8 and noLeadRefused)
  // The rival gives up #10, connects and wins; #10 arrives again.
  run longRivalTest =
    longRivalRoomSetup.expect(activeHead.id == 9 and not(holds(10)) and sawTipTrimmed and not(noLeadTrimmed))
      .then(mark).then(deliverId(10)).expect(activeHead.id == 10)
  // The unrelated #6 goes, not a tip of the fragment that waits.
  run forkedFragmentTest = forkedFragmentSetup.expect(activeHead.id == 9 and holds(10) and not(holds(6)) and noKinEvicted)
}

// The same with `H = 3`.
module evictRoom3HH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 3, MAX_BLOCKS = 18, CAPACITY = 13, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// Both bind, `W + 3·H` slots.
module evictBothRoom {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 10, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// The block table binds, with Collecting phases.
module evictSlotsCollect {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run collectingTest = collectingSetup.expect(activeHead.id == 3 and evictionSafety)
  // The accepted residual (DEC-563): the own #7 goes for a slot, and the node
  // signs on #5 again.
  run ownLostTwinTest =
    ownSlotCollectSetup.expect(not(holds(7)) and holds(8) and sawOwnCollect).then(reenter).expect(activeHead.id == 6)
      .then(signOn(5, 0, 9)).expect(not(noSelfTwin) and evictionRules)
}

// `chain_heads` binds, with Collecting phases.
module evictHeadsCollect {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run markLostTest = markLostCollectSetup.expect(activeHead.seq == 3 and evictionSafety)
  run ownCollectTest = ownCollectSetup.expect(holds(2) and holds(4) and not(holds(6)) and sawRefusal)
}

// Both bind, with Collecting phases (Story 9.6).
module evictBothCollect {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// Q1: no own-block exemption.
module evictOwnNone {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 0, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The own #6 goes for an extension although the foreign #7 could.
  run ownBeforeForeignTest =
    init.then(receiveOn(0, 1, 1, 1)).then(receiveOn(1, 1, 1, 2)).then(receiveOn(2, 1, 1, 3)).then(receiveOn(3, 1, 1, 4))
      .then(receiveOn(4, 2, 1, 5)).then(signOn(4, 0, 6)).then(receiveOn(4, 1, 1, 7)).expect(store.size() == 8)
      .then(receiveOn(5, 0, 1, 8)).expect(not(holds(6)) and holds(7) and not(evictKeepsOwn) and not(sawOwnYielded))
}

// Q1: DEC-274's exemption, the block table only.
module evictOwnSlots {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 1, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // F3: the own #2 is evicted for a head entry; the node signs again on #0.
  run ownSiblingTwinTest =
    ownSiblingSetup.expect(not(holds(2))).then(signOn(0, 1, 5)).expect(not(noSelfTwin))
}

// Q4: the whole own branch is exempt.
module evictWholeOwn {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: false, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run extendedOwnTest = extendedOwnSetup.expect(holds(7) and not(holds(8)) and sawRefusal)
}

// Q2: any branch may be the victim.
module evictKin0 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 0, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // #8's own parent goes: the heavier branch is torn down for its last block.
  run extendVictimTest =
    extendVictimSetup.expect(activeHead.id == 5 and not(holds(7)) and holds(8) and not(noKinEvicted))
}

// Q2: only the parent's branch is kept.
module evictKin1 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 1, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run waitingChildTest = waitingChildSetup.expect(activeHead.id == 7 and not(holds(8)) and not(noKinEvicted))
}

// Q3: a Stored arrival evicts only Stored branches.
module evictCompete {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: true, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run orphanRefusedTest = orphanSetup.expect(not(holds(5)) and holds(2) and noErosion and not(noOrphanRefused))
  // The node never learns that it misses #8.
  run fragmentTest = fragmentSetup.expect(not(holds(9)) and holds(6) and holds(7) and activeHead.id == 5)
}

// The victim order of FR57 as written.
module evictFr57 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 0, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The nearer orphan goes, the far-ahead one (cheap to forge) stays.
  run farOrphanTest = farOrphanSetup.expect(not(holds(3)) and holds(5))
}

// D17: a head entry is taken before the merge.
module evictMergeLate {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: false, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run reverseArrivalTest =
    reverseArrivalSetup.expect(not(noNeedlessEviction))
}

// Q5: exempt own branches never yield.
module evictNoYield {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 0, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // Every later extension meets the same full table: the node stands still.
  run ownFillsTest =
    ownFillsSetup.expect(activeHead.id == 8 and not(headExtensionAdmits))
      .then(receiveOn(8, 1, 1, 10)).expect(activeHead.id == 8 and not(headExtensionAdmits))
}

// Q5: any winning block may take an own branch.
module evictYieldAny {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 2, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The own #4 goes for the rival; its parent #1 is still active, and the node
  // signs on it again.
  run rivalTest = rivalSetup.expect(activeHead.id == 8 and not(holds(4))).then(mark)
    .then(signOn(1, 1, 10)).expect(not(noSelfTwin))
}

// RD5: in Collecting an own branch goes for a head entry too.
module evictHeadOwn {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: true, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The own #2 goes for one foreign orphan; its parent is still active, and the
  // node signs on it again.
  run ownCollectTest = ownCollectSetup.expect(not(holds(2))).then(reenter).expect(activeHead.id == 3)
    .then(signOn(0, 1, 8)).expect(not(noSelfTwin))
}

// RD1: only FR2's pick is kept (DEC-559 as first ratified).
module evictRebuild2 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 2, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The marked #3 goes, the marked top falls to 2, and the node resumes on the
  // shorter #4; a branch from genesis rewinds the `final` #1.
  run markLostTest = markLostSetup.then(restart).expect(activeHead.id == 4)
    .then(receiveOn(0, 3, 1, 8)).expect(not(localFinality))
}

// RD1 with the protocol's smallest `H`, as first ratified and as amended.
module evictRebuild2H3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 2, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run markLostTest = markLostH3Setup.then(restart).expect(activeHead.id == 5)
    .then(receiveOn(0, 3, 1, 8)).expect(not(localFinality))
}
module evictHeadsH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run markLostTest = markLostH3Setup.then(restart).expect(activeHead.id == 7 and holds(4) and evictionSafety)
}

// RD1 in Collecting, without a crash.
module evictRebuild2Collect {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 2, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run markLostTest = markLostCollectSetup.expect(activeHead.seq == 2).then(receiveOn(0, 4, 1, 8)).expect(not(localFinality))
}

// Q6: the marked top is kept, not FR2's pick.
module evictRebuild1 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 1, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run unmarkedHeadTest = unmarkedHeadSetup.then(restart).expect(activeHead.id == 1 and not(restartKeepsWeight))
}

// Q6: at a restart the lowest tip goes.
module evictRebuild0 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 0, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = false, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // F2: the restart evicts #1..#3 for the orphans and loses the `final` #1.
  run manyTipsTest = manyTipsSetup.then(restart).expect(activeHead.id == 0 and not(localFinality))
}

// Q6: in Collecting the lowest tip goes.
module evictRebuild0Collect {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 0, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  // The old chain has the lowest tip: it goes, and the `final` #1 with it.
  run collectingTest = collectingSetup.expect(activeHead.id == 0 and not(localFinality))
}

// ---- Story 9.7: the retry after a switch that failed at Tier 3 ----

// As built: the node stays on the lighter branch.
module retryNone {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(14), RETRY = 0, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run twoHeadsTest = twoHeadsSetup.expect(activeHead.id == 2 and holds(6) and not(noHeavierHead))
  run prefixTest = prefixSetup.expect(activeHead.id == 2 and holds(4) and not(noHeavierHead))
}

// DEC-193 as worded: the admission's other heads.
module retryList {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(14), RETRY = 1, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run twoHeadsTest = twoHeadsSetup.expect(activeHead.id == 6 and retryRules)
  run prefixTest = prefixSetup.expect(activeHead.id == 2 and holds(4) and not(noHeavierHead))
}

// And the failed branch's new tip.
module retryPrefix {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(14), RETRY = 2, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run twoHeadsTest = twoHeadsSetup.expect(activeHead.id == 6 and retryRules)
  run prefixTest = prefixSetup.expect(activeHead.id == 4 and retryRules)
}

// Every side head.
module retryAll {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(14), RETRY = 3, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run twoHeadsTest = twoHeadsSetup.expect(activeHead.id == 6 and retryRules)
  run prefixTest = prefixSetup.expect(activeHead.id == 4 and retryRules)
  // A restart re-admits #5 and picks it; the pass fails on it and FR2 picks
  // again with the marks kept.
  run invalidRivalTest = invalidRivalSetup.then(restart).expect(activeHead.id == 3 and safety)
}

module retryAllH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(16), RETRY = 3, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

module retryPrefixH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(16), RETRY = 2, LATE = false, LOST = 0, WIPE_MARKED = false).*
}

// DEC-469's mark rewrite after a pass that failed on an invalid block of a
// branch that was never active: the lighter but valid #4 is picked next and a
// `final` block is lost. For Story 9.9.
module retryRestartClear {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = 11.to(14), RETRY = 3, LATE = false, LOST = 0, WIPE_MARKED = false).*

  run invalidRivalTest =
    invalidRivalSetup.then(restartFail)
      .then(clearMarkOf(0)).then(clearMarkOf(1)).then(clearMarkOf(2)).then(clearMarkOf(3))
      .then(reacquire).expect(activeHead.id == 4)
      // `restartFail` empties `finals`; #1 was reported final before it.
      .then(receiveOn(0, 2, 2, 8)).expect(not(activeHead.path.exists(p => p._1 == 1)))
}

// ---- Story 9.9: the mark at the end of the call, a corrupt slot, the rewrite ----

// Every head move is marked at the end of its call; the marks go only when an
// FR5 deletion takes a marked block; a failed restore keeps them.
module markLate {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 0, WIPE_MARKED = true).*

  run shorterHeavierTest = shorterHeavierLateSetup.then(restart).expect(activeHead.id == 3 and safety)
  // The crash comes before the mark: the old mark stands one lower, and no
  // `final` was reported from the lost call.
  run crashBeforeMarkTest =
    shorterHeavierLateSetup.then(receiveOn(3, 0, 1, 6)).expect(activeHead.id == 5 and pendingMark)
      .then(restart).expect(activeHead.id == 5 and markRules)
  // #5 fails after its save. It is unmarked, so the marks stay.
  run refusedAfterSaveTest =
    shorterHeavierLateSetup.then(refusedAfterSave(2, 11)).then(restart).expect(activeHead.id == 3 and markRules)
  // An invalid heavier rival that was never active keeps the marks as well.
  run invalidRivalTest =
    shorterHeavierLateSetup.then(receiveOn(4, 1, 1, 11)).then(restart).expect(activeHead.id == 3 and markRules)
}

// The same with `H = 3`.
module markLateH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 0, WIPE_MARKED = true).*
}

// The extension's mark in its own write, as DEC-467 has it.
module markOwnWrite {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = false, LOST = 0, WIPE_MARKED = true).*

  // The refused #5 left a mark above the head. A restart picks it, the pass
  // fails on a marked block, and the marks go. A second crash before the Ready
  // entry re-admits the heavier but shorter #4, which wins.
  run refusedAfterSaveTest =
    shorterHeavierSetup.then(refusedAfterSave(2, 11)).then(restart).fail()
  run refusedAfterSaveLosesFinalTest =
    shorterHeavierSetup.then(refusedAfterSave(2, 11)).then(restartFail)
      .then(clearMarkOf(0)).then(clearMarkOf(1)).then(clearMarkOf(2)).then(clearMarkOf(3))
      .then(restart).expect(activeHead.id == 4)
      // `restartFail` empties `finals`; #1 was reported final before it.
      .then(receiveOn(0, 2, 2, 8)).expect(not(activeHead.path.exists(p => p._1 == 1)))
}

// DEC-320 as worded: the slot is released, a hole in the active chain sends
// the node to Collecting.
module slotReleased {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 12, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(), RETRY = 3, LATE = true, LOST = 1, WIPE_MARKED = true).*

  // The head's slot is lost, and its mark with it; the marked top falls to 2,
  // the node re-enters on the shorter #4, and a branch from genesis rewinds
  // the `final` #1. No crash.
  run headSlotTest =
    shorterHeavierLateSetup.then(corruptOf(3)).then(reenter).expect(activeHead.id == 4)
      .then(receiveOn(0, 2, 2, 8)).expect(not(localFinality))
}

// The block keeps its place; its copy is written over the slot.
module slotRepaired {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 12, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(), RETRY = 3, LATE = true, LOST = 3, WIPE_MARKED = true).*

  run headSlotTest =
    shorterHeavierLateSetup.then(corruptOf(3)).expect(activeHead.id == 3 and not(3.in(marked)))
      .then(repairOf(3)).then(restart).expect(activeHead.id == 3 and markRules)
  run innerSlotTest =
    shorterHeavierLateSetup.then(corruptOf(2)).then(repairOf(2)).then(restart).expect(activeHead.id == 3 and markRules)
}

// The same with `H = 3`.
module slotRepairedH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = false, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(), RETRY = 3, LATE = true, LOST = 3, WIPE_MARKED = true).*
}

// The marks at the end of the call with both tables bound, Collecting phases, a
// failed restore and a failed pass. The branch kept beside FR2's pick is the
// FR21 best of those marked at the marked top.
module markLateEvict {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 5, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(11, 12), RETRY = 0, LATE = true, LOST = 0, WIPE_MARKED = true).*

  run twoMarkedTopsTest = twoMarkedTopsSetup.then(restart).expect(activeHead.id == 5 and evictionSafety)
  run lateMarkTest = lateMarkSetup.then(restart).expect(activeHead.id == 8 and evictionSafety)
}

// The same with the order before DEC-655, which does not ask whether FR2 can take
// the branch: the new head, still unmarked, goes and the lighter #3 is back.
module markLateEvictOrder {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 4, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(11, 12), RETRY = 0, LATE = true, LOST = 0, WIPE_MARKED = true).*

  run lateMarkTest = lateMarkSetup.then(restart).expect(activeHead.id == 3 and not(restartKeepsWeight))
}

// The same with DEC-559's choice, the lowest hash: the old head's branch goes
// for the lighter #3, and the pick then fails.
module markLateEvictHash {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 8, MAX_HEADS = 3, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = true, COLLECT = true, BAD = Set(11, 12), RETRY = 0, LATE = true, LOST = 0, WIPE_MARKED = true).*

  run twoMarkedTopsTest = twoMarkedTopsSetup.then(restart).expect(activeHead.id == 3 and not(restartKeepsWeight))
}

// The conformance source of Story 9.9: `W` and `H` that a chain configuration
// accepts (`H >= 3`).
module markLateW6 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 0, WIPE_MARKED = true).*
}

// The ratified rule: the slot is released, the node re-acquires with the marks it
// has left, and earlier `final` confirmations carry no guarantee.
module slotLost {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 4, H = 2, MAX_BLOCKS = 14, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 2, WIPE_MARKED = true).*

  // An inner slot: the head's mark stands, so the shorter #4 is no candidate.
  // The node waits, #2 comes back, and it resumes on its old head.
  run innerSlotWaitsTest = shorterHeavierLateSetup.then(corruptOf(2)).expect(collecting).then(reenter).fail()
  run innerSlotTest =
    shorterHeavierLateSetup.then(corruptOf(2)).then(deliverBlock(byId(created, 2))).then(reenter)
      .expect(activeHead.id == 3 and markRules)
  // The head's slot: its mark goes with it, and the node may resume on #4. Its
  // earlier `final` #1 carries no guarantee.
  run headSlotTest =
    shorterHeavierLateSetup.then(corruptOf(3)).expect(collecting and finals == Set())
      .then(reenter).expect(activeHead.id == 4 and markRules)
  // Several slots: the same rule, one mark less each time.
  run everySlotTest =
    shorterHeavierLateSetup.then(corruptOf(2)).then(corruptMore(3)).then(corruptMore(4)).then(corruptMore(1))
      .then(reenter).expect(activeHead.id == 0 and marked == Set(0) and markRules)
}

module slotLostH3 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 5, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 2, WIPE_MARKED = true).*
}

module slotLostW6 {
  import blocktree(FR2_RULE = 3, MAX_TWINS = 2, FALLBACKS = true, CLEAR_ON_RESTORE_FAIL = false, DECAY = false, W = 6, H = 3, MAX_BLOCKS = 16, CAPACITY = 99, MAX_HEADS = 99, RULES = { victim: 1, own: 2, trim: true, tip: true, kin: 3, compete: false, merge: true, rebuild: 3, headOwn: false, yield: 1, single: true }, ORPHANS = true, OWN = false, COLLECT = false, BAD = Set(11, 12), RETRY = 3, LATE = true, LOST = 2, WIPE_MARKED = true).*
}
