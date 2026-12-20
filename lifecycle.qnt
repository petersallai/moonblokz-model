// -*- mode: Bluespec; -*-

// Deviation and twin lifecycles across nodes: can their interaction freeze
// the chain, or split it for good, and in which cases?
//
// `N` nodes, each with its own block tree and active head. A block is
// created by a node on its own tree and reaches the others by delivery, one
// node at a time, in any order; a node accepts a block whose parent it holds
// and that attaches inside its FR58 bound, and keeps only what lies inside
// that bound (reclaim).
//
// Rules modelled (PRD; DEC numbers per rule):
// - Creator order: the top at position `q` is node `q mod N`, a node's rank
//   is its distance from it (an abstraction of the FR38 vote order, the same
//   on every branch). Grace timing is abstracted away: any rank may create at
//   any time, so every interleaving of silent and late creators is explored.
// - The top makes a normal block; any other rank a deviation (FR12), which
//   opens a run (FR27, DEC-258, DEC-484): only its creator extends it, with a
//   replay at a position with a due obligation (`OBLIG`) up to `p + H − 1`
//   and the approval evidence at the first position without one, by `p + H`,
//   once a strict majority of `A'` (every node but the proposer and the top)
//   supports it. The proposer may build on its run while the run's parent is
//   on its active chain, also when a sibling is its head (FR27).
// - Support (FR12): a member supports a deviation whose parent is on its
//   active chain, above its floor `S_head − H`, one deviation per (proposer,
//   sequence), and none once it holds an approval evidence at that sequence
//   on its active chain or the top's own block there (DEC-183).
// - DEC-200 sibling: a node whose head lies in another proposer's open
//   deviation run makes its own deviation on the run's parent.
// - Twins (FR70): only nodes in `BYZ` sign a second child of a parent: they
//   may copy any block of theirs (`equivocate`), up to `MAX_TWINS` children.
//   The hold keeps a node on the twin it adopted first unless the candidate
//   segment carries an approved fact block for the conflict (DEC-474).
// - Fact blocks (FR71): the node whose head is not inside a run, holding both
//   twins of a conflict `(c, s, P)` with `s ∈ [f − H, f − 1]` and no fact
//   block for it on its chain, makes one as its next block — round-opening
//   at `f ≤ s + H − 1` (the lowest such `s`, DEC-481), penalty-only at
//   `f = s + H`. The top makes it in normal form; with `DEV_FORM` (DEC-500,
//   DEC-501) a lower rank makes it in deviation form, its round its rank;
//   without, a lower rank makes an ordinary deviation (before DEC-500).
//   A round's run holds its replays until the package is complete
//   (DEC-277 (a)); its members are every node but `c`, a strict majority
//   approves (FR71; the subgroup is all of `A'` while `|A'| ≤ 79`); a member
//   supports one side per `(c, s, k)` and none once it holds an approval of
//   the conflict. A penalty-only block in deviation form opens an ordinary
//   deviation run (DEC-281). Retries (DEC-282): a node whose head is an open
//   round's opener makes a sibling fact block with its own, higher rank.
//   DEC-501: a node whose head lies in a penalty-only block's deviation run
//   re-proposes it as its own; without `DEV_FORM` a fact block gets none.
// - FR21: normal 2, deviation 1, replay 0, approval evidence `10·(k + 1)`
//   for rank or round `k` (it outweighs every normal branch within `H`); a
//   head extension is always adopted; another arriving block is adopted when
//   it outranks the head, attaches inside the bound and is not held (FR22,
//   trigger only: the arriving block's branch is compared).
//
// Not modelled: penalties (FR72, the order does not change), the window and
// FR21 admissibility (W is large), restarts, registrations, Tier 3.
//
// Delivery is bounded: no block is created while a block some honest node
// has held for `LAG` creations is still missing at another honest node that
// would accept it (`LAG` large: any partition).
//
// Properties: `noPermanentSplit` — no two honest heads whose divergence lies
// below both of their switch bounds (neither can ever adopt the other's
// branch); `noFreeze` — the honest nodes always have something to do: a
// block to create, deliver or support (with traffic, a quiescent honest
// network is stuck for good, whatever the equivocators do next);
// `unapprovedBounded` — DEC-277's bound across nodes.
//
// The subgroup is all of `A'` (exact while `|A'| ≤ 79`, every MVP-size
// network): a retry draws the same members.
module lifecycle {
  const N: int
  const BYZ: Set[int]
  const H: int
  const OBLIG: Set[int]
  // DEC-265 clean slots: every position `q ≡ SLOT − 1 (mod SLOT)` carries no
  // obligation (0: none beyond `OBLIG`). Today `SLOT = H`.
  const SLOT: int
  const LAG: int
  const MAX_BLOCKS: int
  const MAX_TWINS: int
  const DEV_FORM: bool
  // O-052 (amended): with `HOLD = false` twins are ordinary siblings — no
  // FR70 hold, no FR71 fact block or round; FR21 branch value decides (the
  // evidence for the FR72 penalty is block content, outside this model).
  const HOLD: bool
  // O-055 (Story 9.2): the DEC-200 sibling's precondition. `true`: the head
  // lies in another proposer's open run (the general rule, used by every
  // instance before Story 9.2); `false`: as built in `api/sibling.rs`
  // `sibling_due` — the head is the run's opener itself.
  const SIB_RUN: bool
  // O-054 (Story 9.2): positions whose mempool is empty; each carries a due
  // obligation (a quiet position without one is a wait for traffic, not a
  // stall). Outside a run the top makes its replay at once (FR45, DEC-448
  // lifted); a lower rank may make its deviation-form replay only when a
  // due obligation arms the grace schedule (`ARM_DUE`), as an includable
  // transaction does (DEC-488, DEC-492). Runs are unaffected (their replays
  // and approval evidence do not wait for transactions).
  const QUIET: Set[int]
  const ARM_DUE: bool
  // E9-3 / DEC-513 (Story 9.3): positions whose due obligation is a balance
  // (FR50 seed-source) replay that a proposer cannot build while its run's
  // tip lies off its own active chain — the interim "no balance replay off
  // the active branch" (its entries are the off-chain branch's state at
  // `q − 1`, which the active projections do not hold). The tip is off the
  // active chain for a DEC-200 sibling's run and for an own deviation beside
  // a heavier block at `p`. Empty: an exact off-chain mechanism, the
  // assumption of every instance before Story 9.3.
  const OFF_SEED: Set[int]

  pure val NODES = 0.to(N - 1)
  pure val HONEST = NODES.exclude(BYZ)

  pure val NORMAL = 0
  pure val DEV = 1
  pure val REPLAY = 2
  pure val EVID = 3
  pure val ROUND = 4
  pure val PEN = 5

  // A twin conflict: (creator, sequence, parent id).
  type Key = (int, int, int)
  pure val NOKEY: Key = (-1, -1, -1)

  // `anc`: sequence → id of the block and its ancestors. `round`: a fact
  // block's round, an approval evidence's rank `k`. `proves`: a fact block's
  // conflict. `approves`: the opener an approval evidence closes.
  type Block = {
    id: int, parent: int, seq: int, creator: int, kind: int, round: int,
    proves: Key, approves: int, cum: int, anc: int -> int
  }

  pure val GENESIS: Block = {
    id: 0, parent: -1, seq: 0, creator: -1, kind: NORMAL, round: 0,
    proves: NOKEY, approves: -1, cum: 0, anc: Map(0 -> 0)
  }

  var blk: int -> Block
  var known: int -> Set[int]
  var hdOf: int -> int
  var supp: Set[(int, int)]
  // When an honest node first held a block (in creations), for `LAG`.
  var rel: int -> int
  var nextId: int

  // ---- pure helpers ----

  pure def top(q: int): int = q % N
  pure def rank(n: int, q: int): int = (n - q % N + N) % N
  pure def twinKey(b: Block): Key = (b.creator, b.seq, b.parent)
  pure def devForm(b: Block): bool = b.creator != top(b.seq)
  pure def opensRun(b: Block): bool =
    b.kind == DEV or b.kind == ROUND or (b.kind == PEN and devForm(b))
  pure def isFact(b: Block): bool = b.kind == ROUND or b.kind == PEN

  pure def valueOf(kind: int, creator: int, q: int, k: int): int =
    if (kind == NORMAL) 2
    else if (kind == DEV) 1
    else if (kind == REPLAY) 0
    else if (kind == EVID) 10 * (k + 1)
    else if (creator == top(q)) 2 else 1

  pure def mk(p: Block, id: int, n: int, kind: int, k: int, pr: Key, ap: int): Block = {
    id: id, parent: p.id, seq: p.seq + 1, creator: n, kind: kind, round: k,
    proves: pr, approves: ap, cum: p.cum + valueOf(kind, n, p.seq + 1, k),
    anc: p.anc.put(p.seq + 1, id)
  }

  // FR21: branch value, then the lower hash (here the id).
  pure def outranks(a: Block, b: Block): bool =
    a.cum > b.cum or (a.cum == b.cum and a.id < b.id)

  pure def onChain(b: Block, hd: Block): bool =
    b.seq <= hd.seq and hd.anc.get(b.seq) == b.id

  // The last sequence the two chains share.
  pure def forkSeq(a: Block, b: Block): int =
    a.anc.keys().filter(q => q <= b.seq and b.anc.get(q) == a.anc.get(q))
      .fold(-1, (m, q) => if (q > m) q else m)

  pure def withinBound(b: Block, hd: Block): bool = forkSeq(b, hd) >= hd.seq - H

  pure def at(bm: int -> Block, hd: Block, q: int): Block = bm.get(hd.anc.get(q))

  pure def chain(bm: int -> Block, hd: Block): Set[Block] = hd.anc.keys().map(q => at(bm, hd, q))

  pure def members(o: Block): Set[int] =
    if (o.kind == ROUND) NODES.exclude(Set(o.proves._1))
    else NODES.exclude(Set(o.creator, top(o.seq)))

  pure def need(o: Block): int = members(o).size() / 2 + 1

  // The rank `k` an approval of `o` is valued with.
  pure def kOf(o: Block): int = if (o.kind == ROUND) o.round else rank(o.creator, o.seq)

  // The open run at `hd`: its opener's id, or -1.
  pure def openRun(bm: int -> Block, hd: Block): int = {
    val ops = chain(bm, hd).filter(b => opensRun(b))
    if (ops.size() == 0) -1
    else {
      val o = ops.fold(GENESIS, (m, b) => if (b.seq > m.seq) b else m)
      if (chain(bm, hd).exists(b => b.kind == EVID and b.approves == o.id)) -1 else o.id
    }
  }

  pure def hasFactFor(bm: int -> Block, hd: Block, c: int, s: int): bool =
    chain(bm, hd).exists(b => isFact(b) and b.proves._1 == c and b.proves._2 == s)

  // An approved round for `key` on `hd`'s chain above sequence `from`.
  pure def approvedAbove(bm: int -> Block, hd: Block, from: int, key: Key): bool =
    chain(bm, hd).exists(f => f.seq > from and f.kind == ROUND and f.proves == key
      and chain(bm, hd).exists(e => e.kind == EVID and e.approves == f.id))

  // FR70 hold (DEC-474: lifted by an approved round for the conflict).
  pure def held(bm: int -> Block, cand: Block, hd: Block): bool = {
    val f = forkSeq(cand, hd)
    val q = f + 1
    HOLD and q <= cand.seq and q <= hd.seq and {
      val ci = at(bm, cand, q)
      val ai = at(bm, hd, q)
      ci.creator == ai.creator and not(approvedAbove(bm, cand, f, twinKey(ai)))
    }
  }

  // FR22 on a block's arrival or creation.
  pure def adopt(bm: int -> Block, hd: Block, b: Block): int =
    if (b.parent == hd.id) b.id
    else if (outranks(b, hd) and withinBound(b, hd) and not(held(bm, b, hd))) b.id
    else hd.id

  // FR58 reclaim: the active chain and the branches inside the bound.
  pure def reclaim(bm: int -> Block, ks: Set[int], hd: Block): Set[int] =
    ks.filter(j => onChain(bm.get(j), hd) or withinBound(bm.get(j), hd))

  // ---- state readers ----

  def B(i: int): Block = blk.get(i)
  def hd(n: int): Block = blk.get(hdOf.get(n))

  def signedChild(n: int, pid: int): bool =
    blk.keys().exists(j => blk.get(j).creator == n and blk.get(j).parent == pid)

  pure def due(q: int): bool = q.in(OBLIG) and (SLOT == 0 or q % SLOT != SLOT - 1)

  def complete(o: Block): bool =
    supp.filter(s => s._2 == o.id and members(o).contains(s._1)).size() >= need(o)

  // The other twins `n` holds of conflicts due at `hd.seq + 1` (FR71 scan).
  def dueProofs(n: int, h: Block): Set[Block] = {
    val q = h.seq + 1
    known.get(n).map(j => blk.get(j)).filter(y =>
      y.seq >= 1 and y.seq >= q - H and y.seq <= h.seq and not(onChain(y, h))
        and twinKey(at(blk, h, y.seq)) == twinKey(y)
        and not(hasFactFor(blk, h, y.creator, y.seq)))
  }

  pure def lowest(ys: Set[Block]): Block =
    ys.fold({ ...GENESIS, seq: 1000000 }, (m, y) =>
      if (y.seq < m.seq or (y.seq == m.seq and y.id < m.id)) y else m)

  // The run tips `n` may extend: its own open openers whose parent is on its
  // active chain and whose discard does not hold (FR27).
  def ownRunMoves(n: int): Set[Block] = {
    val h = hd(n)
    known.get(n).map(j => blk.get(j)).filter(o =>
      o.creator == n and opensRun(o)
        and onChain(blk.get(o.parent), h)
        and o.seq + H > h.seq
        and not(known.get(n).exists(j => blk.get(j).kind == EVID and blk.get(j).approves == o.id))
        and not(chain(blk, h).exists(e => e.kind == EVID and blk.get(e.approves).seq == o.seq))
        and (o.kind == ROUND or not(known.get(n).exists(j => {
          val u = blk.get(j)
          u.creator == top(o.seq) and u.seq == o.seq and u.parent == o.parent
        }))))
    .map(o => {
      // The run's tip: the highest of `n`'s blocks above `o` that `n` holds.
      val tip = known.get(n).map(j => blk.get(j))
        .filter(t => onChain(o, t) and chain(blk, t).forall(b => b.seq <= o.seq or b.creator == n))
        .fold(o, (m, t) => if (t.seq > m.seq) t else m)
      val q = tip.seq + 1
      val c = complete(o)
      if (signedChild(n, tip.id)) Set()
      else if (due(q) and q <= o.seq + H - 1 and (c or o.kind != ROUND))
        (if (q.in(OFF_SEED) and not(onChain(tip, h))) Set()
         else Set(mk(tip, nextId, n, REPLAY, 0, NOKEY, -1)))
      else if (c and not(due(q)) and q <= o.seq + H)
        Set(mk(tip, nextId, n, EVID, kOf(o), NOKEY, o.id))
      else Set()
    }).flatten()
  }

  // Every block `n` may create now.
  def candidates(n: int): Set[Block] = {
    val h = hd(n)
    val o = openRun(blk, h)
    val q = h.seq + 1
    val k = rank(n, q)
    val own = ownRunMoves(n)
    if (o >= 0) {
      val d = blk.get(o)
      val p = blk.get(d.parent)
      val kd = rank(n, d.seq)
      if (d.creator == n or signedChild(n, d.parent) or kd == 0) own
      else if (not(SIB_RUN) and h.id != o) own
      // The sibling waits for its grace rank (`sibling_due`: `grace_rank > 0`);
      // inside a run the schedule arms only on the run's own fill, so at a
      // quiet position it needs the due obligation to arm it (O-054).
      else if (d.seq.in(QUIET) and not(ARM_DUE)) own
      else if (d.kind == ROUND)
        (if (kd > d.round) own.union(Set(mk(p, nextId, n, ROUND, kd, d.proves, -1))) else own)
      else if (d.kind == DEV) own.union(Set(mk(p, nextId, n, DEV, 0, NOKEY, -1)))
      else if (DEV_FORM) own.union(Set(mk(p, nextId, n, PEN, 0, d.proves, -1)))
      else own
    } else if (signedChild(n, h.id)) own
    else {
      val ys = if (HOLD) dueProofs(n, h) else Set()
      val rounds = ys.filter(y => q <= y.seq + H - 1)
      val pens = ys.filter(y => q == y.seq + H)
      val b =
        if (rounds.size() > 0) {
          val y = lowest(rounds)
          if (k == 0 or DEV_FORM) mk(h, nextId, n, ROUND, k, twinKey(y), -1)
          else mk(h, nextId, n, DEV, 0, NOKEY, -1)
        } else if (pens.size() > 0) {
          val y = lowest(pens)
          if (k == 0 or DEV_FORM) mk(h, nextId, n, PEN, 0, twinKey(y), -1)
          else mk(h, nextId, n, DEV, 0, NOKEY, -1)
        } else if (k == 0) mk(h, nextId, n, NORMAL, 0, NOKEY, -1)
        else mk(h, nextId, n, DEV, 0, NOKEY, -1)
      // A quiet position: only a due replay is creatable, by a lower rank
      // only once the obligation arms the grace schedule (O-054).
      // A fact block is mandatory work and does not wait (FR71).
      if (q.in(QUIET) and (b.kind == NORMAL or b.kind == DEV)
        and (not(due(q)) or (k > 0 and not(ARM_DUE)))) own
      else own.union(Set(b))
    }
  }

  def canSupport(m: int, j: int): bool = {
    val t = blk.get(j)
    val h = hd(m)
    all {
      known.get(m).contains(j),
      opensRun(t),
      not(supp.contains((m, j))),
      members(t).contains(m),
      onChain(blk.get(t.parent), h),
      t.seq > h.seq - H,
      if (t.kind == ROUND) all {
        not(supp.exists(s => s._1 == m and s._2 != j and blk.get(s._2).kind == ROUND
          and blk.get(s._2).proves == t.proves and blk.get(s._2).round == t.round)),
        not(chain(blk, h).exists(e => e.kind == EVID and blk.get(e.approves).kind == ROUND
          and blk.get(e.approves).proves == t.proves)),
      } else all {
        not(supp.exists(s => s._1 == m and s._2 != j and blk.get(s._2).kind != ROUND
          and blk.get(s._2).seq == t.seq and blk.get(s._2).creator == t.creator)),
        not(chain(blk, h).exists(e => e.kind == EVID and blk.get(e.approves).seq == t.seq)),
        not(known.get(m).exists(i => blk.get(i).creator == top(t.seq)
          and blk.get(i).seq == t.seq and blk.get(i).parent == t.parent)),
      },
    }
  }

  def supportable(m: int): Set[int] = known.get(m).filter(j => canSupport(m, j))

  def deliverable(n: int, j: int): bool = {
    val b = blk.get(j)
    not(known.get(n).contains(j)) and known.get(n).contains(b.parent) and withinBound(b, hd(n))
  }

  // Blocks some node holds that `n` would accept.
  def pending(n: int): Set[int] =
    NODES.map(m => known.get(m)).flatten().filter(j => deliverable(n, j))

  def timely: bool =
    rel.keys().forall(j => rel.get(j) + LAG > nextId
      or HONEST.forall(n => not(deliverable(n, j))))

  // ---- actions ----

  action init = all {
    blk' = Map(0 -> GENESIS),
    known' = NODES.mapBy(n => Set(0)),
    hdOf' = NODES.mapBy(n => 0),
    supp' = Set(),
    rel' = Map(0 -> 0),
    nextId' = 1,
  }

  action addBlock(n: int, b: Block): bool = {
    val bm = blk.put(b.id, b)
    val nh = bm.get(adopt(bm, hd(n), b))
    all {
      blk' = bm,
      known' = known.set(n, reclaim(bm, known.get(n).union(Set(b.id)), nh)),
      hdOf' = hdOf.set(n, nh.id),
      supp' = supp,
      rel' = if (n.in(HONEST)) rel.put(b.id, nextId) else rel,
      nextId' = nextId + 1,
    }
  }

  action create(n: int): bool = {
    val cs = candidates(n)
    all {
      nextId < MAX_BLOCKS,
      timely,
      cs.size() > 0,
      nondet b = cs.oneOf()
      addBlock(n, b),
    }
  }

  // An equivocator signs a second child of a parent: a copy of one of its
  // blocks with another hash. It holds the copy; it does not adopt it.
  action equivocate(j: int): bool = {
    val x = blk.get(j)
    val y = { ...x, id: nextId, anc: x.anc.put(x.seq, nextId) }
    all {
      nextId < MAX_BLOCKS,
      timely,
      j > 0,
      x.creator.in(BYZ),
      blk.keys().filter(i => twinKey(blk.get(i)) == twinKey(x)).size() < MAX_TWINS,
      blk' = blk.put(nextId, y),
      known' = known.set(x.creator, known.get(x.creator).union(Set(nextId))),
      hdOf' = hdOf,
      supp' = supp,
      rel' = rel,
      nextId' = nextId + 1,
    }
  }

  action deliver(n: int, j: int): bool = {
    val b = blk.get(j)
    val nh = blk.get(adopt(blk, hd(n), b))
    all {
      deliverable(n, j),
      known' = known.set(n, reclaim(blk, known.get(n).union(Set(j)), nh)),
      hdOf' = hdOf.set(n, nh.id),
      rel' = if (n.in(HONEST) and not(rel.keys().contains(j))) rel.put(j, nextId) else rel,
      blk' = blk,
      supp' = supp,
      nextId' = nextId,
    }
  }

  action support(m: int, j: int): bool = all {
    canSupport(m, j),
    supp' = supp.union(Set((m, j))),
    blk' = blk, known' = known, hdOf' = hdOf, rel' = rel, nextId' = nextId,
  }

  // ---- scenario helpers ----

  // `n` creates its candidate of kind `kd` (the tests make it unique).
  action createKind(n: int, kd: int): bool = {
    val cs = candidates(n).filter(b => b.kind == kd)
    all {
      nextId < MAX_BLOCKS,
      timely,
      cs.size() == 1,
      nondet b = cs.oneOf()
      addBlock(n, b),
    }
  }

  // `n` receives, in creation order, every block it would accept.
  pure def syncPure(bm: int -> Block, ks: Set[int], h: int, upTo: int): (Set[int], int) =
    range(1, upTo).foldl((ks, h), (acc, j) => {
      val b = bm.get(j)
      val hh = bm.get(acc._2)
      if (not(acc._1.contains(j)) and acc._1.contains(b.parent) and withinBound(b, hh)) {
        val nh = adopt(bm, hh, b)
        (reclaim(bm, acc._1.union(Set(j)), bm.get(nh)), nh)
      } else acc
    })

  action sync(n: int): bool = {
    val r = syncPure(blk, known.get(n), hdOf.get(n), nextId)
    val fresh = r._1.exclude(known.get(n))
    all {
      known' = known.set(n, r._1),
      hdOf' = hdOf.set(n, r._2),
      rel' = if (n.in(HONEST)) fresh.fold(rel, (m, j) => if (m.keys().contains(j)) m else m.put(j, nextId)) else rel,
      blk' = blk, supp' = supp, nextId' = nextId,
    }
  }

  action syncHonest: bool = {
    val rs = HONEST.mapBy(n => syncPure(blk, known.get(n), hdOf.get(n), nextId))
    val fresh = HONEST.map(n => rs.get(n)._1.exclude(known.get(n))).flatten()
    all {
      known' = NODES.mapBy(n => if (n.in(HONEST)) rs.get(n)._1 else known.get(n)),
      hdOf' = NODES.mapBy(n => if (n.in(HONEST)) rs.get(n)._2 else hdOf.get(n)),
      rel' = fresh.fold(rel, (m, j) => if (m.keys().contains(j)) m else m.put(j, nextId)),
      blk' = blk, supp' = supp, nextId' = nextId,
    }
  }

  action createAny = {
    nondet n = NODES.oneOf()
    create(n)
  }

  action deliverAny = {
    nondet n = NODES.oneOf()
    val ps = pending(n)
    all {
      ps.size() > 0,
      nondet j = ps.oneOf()
      deliver(n, j),
    }
  }

  action supportAny = {
    nondet m = NODES.oneOf()
    val ss = supportable(m)
    all {
      ss.size() > 0,
      nondet j = ss.oneOf()
      support(m, j),
    }
  }

  action equivocateAny = {
    val xs = blk.keys().filter(j => j > 0 and blk.get(j).creator.in(BYZ))
    all {
      xs.size() > 0,
      nondet j = xs.oneOf()
      equivocate(j),
    }
  }

  action step = any { createAny, deliverAny, supportAny, equivocateAny }

  // ---- properties ----

  // Neither of two honest nodes can ever adopt the other's branch.
  val noPermanentSplit: bool = HONEST.forall(a => HONEST.forall(b => {
    val f = forkSeq(hd(a), hd(b))
    not(f < hd(a).seq - H and f < hd(b).seq - H)
  }))

  // The honest network can still do something (with traffic, quiescence
  // is a freeze: nothing an honest node may do changes any head).
  val quiescent: bool =
    HONEST.forall(n => pending(n).filter(j => HONEST.exists(m => known.get(m).contains(j))).size() == 0
      and candidates(n).size() == 0 and supportable(n).size() == 0)
  val noFreeze: bool = not(quiescent)

  // DEC-277's bound across nodes: while honest nodes stand on two twins of
  // a conflict, a side without an approved round never passes `s + H − 1`
  // (past it, the side can neither open a round nor switch to the other).
  // A round whose package is complete counts as approved: its replays come
  // before its approval evidence (DEC-277 (a)).
  val unapprovedBounded: bool = HONEST.forall(a => HONEST.forall(b => {
    val f = forkSeq(hd(a), hd(b))
    val q = f + 1
    q > hd(a).seq or q > hd(b).seq or {
      val x = at(blk, hd(a), q)
      x.creator != at(blk, hd(b), q).creator
        or hd(a).seq <= q + H - 1
        or approvedAbove(blk, hd(a), f, twinKey(x))
        or chain(blk, hd(a)).exists(r => r.seq > f and r.kind == ROUND
          and r.proves == twinKey(x) and complete(r))
    }
  }))

  val liveness: bool = noPermanentSplit and noFreeze and unapprovedBounded

  // Witnesses (each should be violated: the model reaches the case).
  val noApproval: bool = blk.keys().forall(j => blk.get(j).kind != EVID)
  val noApprovedRound: bool = blk.keys().forall(j => blk.get(j).kind != EVID
    or blk.get(blk.get(j).approves).kind != ROUND)
  val noTwinOnTwoHeads: bool = HONEST.forall(a => HONEST.forall(b => {
    val f = forkSeq(hd(a), hd(b))
    f + 1 > hd(a).seq or f + 1 > hd(b).seq
      or at(blk, hd(a), f + 1).creator != at(blk, hd(b), f + 1).creator
  }))
}

// Honest nodes only: the calibration (no split, no freeze expected).
module lifecycleHonest {
  import lifecycle(N = 5, BYZ = Set(), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// One equivocator, timely delivery, no replays; DEC-500 / DEC-501 as built.
module lifecycleByz {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  // Nested twins: the equivocator, a deviation proposer at 1, sends one
  // deviation to the top #1 and to #3, the other to #0, #2, #4; it gets the
  // second approved and twins the approval evidence too (#0 and #4 on one,
  // #2 on the other). Three held groups, 2 / 2 / 1 of five: the top's side
  // is pinned in the equivocator's open run (no fact block can follow it,
  // its DEC-200 sibling finds every other member stopped by DEC-183), and
  // the rounds on the other two need 3 supporters each.
  run nestedTwinsFreezeTest =
    init
      .then(createKind(5, DEV))
      .then(equivocate(1))
      .then(deliver(1, 1)).then(deliver(3, 1))
      .then(deliver(0, 2)).then(deliver(2, 2)).then(deliver(4, 2))
      .then(syncHonest)
      .then(support(0, 2)).then(support(2, 2)).then(support(4, 2)).then(support(3, 2))
      .then(createKind(5, EVID))
      .then(equivocate(3))
      .then(deliver(0, 3)).then(deliver(4, 3)).then(deliver(2, 4))
      .then(syncHonest)
      .then(createKind(4, ROUND))
      .then(syncHonest)
      .then(createKind(2, ROUND))
      .then(syncHonest)
      .then(createKind(3, DEV))
      .then(syncHonest)
      .then(support(4, 5)).then(support(0, 5)).then(support(2, 6))
      .then(createKind(0, ROUND))
      .then(syncHonest)
      .then(support(0, 8)).then(support(4, 8))
      .expect(quiescent and hdOf.get(1) == 1 and hdOf.get(3) == 1
        and hdOf.get(0) == 5 and hdOf.get(4) == 5 and hdOf.get(2) == 6)
}

// The same before DEC-500 / DEC-501.
module lifecycleByzBefore500 {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = false, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// One equivocator with due replays at every position but the DEC-265 slots.
module lifecycleByzReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(1, 3, 4, 6, 7, 9, 10, 12), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// One equivocator signing three twins of one block (one conflict, DEC-474).
module lifecycleThreeTwins {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 3, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// Five nodes, one equivocator: four honest nodes, so two sides can tie.
module lifecycleTie {
  import lifecycle(N = 5, BYZ = Set(4), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  // The equivocator, the top at 4, sends one twin to #0 and #1, the other
  // to #2 and #3. Each side opens a round and retries it; a round needs 3 of
  // the 4 members (all but `c`), a member supports only a round whose parent
  // is on its chain, and the hold keeps each side on its twin: nothing is
  // left to do, on either side, ever.
  run tieFreezesTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest)
      .then(createKind(2, NORMAL)).then(syncHonest)
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(4))
      .then(createKind(4, NORMAL))
      .then(equivocate(4))
      .then(deliver(0, 4)).then(deliver(1, 4))
      .then(deliver(2, 5)).then(deliver(3, 5))
      .then(syncHonest)
      .then(createKind(0, ROUND))
      .then(createKind(2, ROUND))
      .then(syncHonest)
      .then(support(0, 6)).then(support(1, 6))
      .then(support(2, 7)).then(support(3, 7))
      .then(createKind(1, ROUND))
      .then(createKind(3, ROUND))
      .then(syncHonest)
      .then(support(0, 8)).then(support(1, 8))
      .then(support(2, 9)).then(support(3, 9))
      .expect(quiescent and hdOf.get(0) == 6 and hdOf.get(1) == 6
        and hdOf.get(2) == 7 and hdOf.get(3) == 7)
}

// H = 4 with no due replay (a run is its opener and its approval evidence).
module lifecycleH4 {
  import lifecycle(N = 6, BYZ = Set(4), H = 4, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// H = 4 with due replays at every position but the DEC-265 slots (3 mod 4).
module lifecycleH4Replays {
  import lifecycle(N = 6, BYZ = Set(4), H = 4, OBLIG = Set(1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// H = 5 with no due replay.
module lifecycleH5 {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// H = 5 with due replays at every position but the DEC-265 slots (4 mod 5).
module lifecycleH5Replays {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// H1 — a twin learned while an honest ordinary deviation run is open.
// The equivocator is the top at 5; #0 alone takes its twin #6, #1..#4 take
// #5. #1, rank 1 at 6, deviates before #6 reaches it; the fact block must
// wait for the run's approval evidence (FR71, DEC-281).
module lifecycleRunReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 5, OBLIG = Set(7, 8), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  run prefix =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(4, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(5, NORMAL))
      .then(equivocate(5))
      .then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(deliver(0, 6))
      .then(createKind(1, DEV))
      .then(syncHonest)
      .then(createKind(0, ROUND))
      .then(support(0, 8))
      .then(support(2, 7)).then(support(3, 7)).then(support(4, 7))

  // Due replays at 7 and 8 fill the run: its approval evidence lands at the
  // DEC-265 slot 9, and the fact block's first position is 10 = s + H,
  // penalty-only. #0's round needs 3 of 5 and has only itself: #0 is
  // stranded, held on its twin, and the majority side has moved past the
  // bound it would need to come back.
  run deviationRunPushesFactTest =
    prefix
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, EVID)).then(syncHonest)
      .then(createKind(4, PEN)).then(syncHonest)
      .expect(not(unapprovedBounded) and hdOf.get(0) == 8 and hdOf.get(4) == 12)
}

// The control: the same with no due replay. The approval evidence lands at
// 7, the round opens at 8 ≤ s + H − 1, is approved by the majority side, and
// lifts #0's hold.
module lifecycleRunNoReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 5, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  run deviationRunLeavesRoomTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(4, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(5, NORMAL))
      .then(equivocate(5))
      .then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(deliver(0, 6))
      .then(createKind(1, DEV))
      .then(syncHonest)
      .then(createKind(0, ROUND))
      .then(support(0, 8))
      .then(support(2, 7)).then(support(3, 7)).then(support(4, 7))
      .then(createKind(1, EVID)).then(syncHonest)
      .then(createKind(2, ROUND)).then(syncHonest)
      .then(support(1, 10)).then(support(2, 10)).then(support(3, 10))
      .then(createKind(2, EVID)).then(syncHonest)
      .expect(unapprovedBounded and HONEST.forall(n => hdOf.get(n) == 11))

  // H2 — two openers at one position: the top's round 0 and rank 1's round
  // 1 (DEC-500), made before either saw the other. Their round indices
  // differ, so a member may support both and both packages complete. The
  // first approval evidence on a node's chain discards the other opener's
  // run (FR27), and as the openers are not twins every node follows it.
  run openers =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(4, NORMAL)).then(syncHonest).then(sync(5))
      .then(createKind(5, NORMAL))
      .then(equivocate(5))
      .then(deliver(0, 5)).then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(syncHonest)
      .then(createKind(0, ROUND))
      .then(createKind(1, ROUND))
      .then(syncHonest)
      .then(support(0, 7)).then(support(2, 7)).then(support(3, 7))
      .then(support(1, 8)).then(support(4, 8)).then(support(2, 8))

  run twoOpenersTopFirstTest =
    openers
      .then(createKind(0, EVID)).then(syncHonest)
      .expect(liveness and HONEST.forall(n => hdOf.get(n) == 9)
        and candidates(1).filter(b => b.kind == EVID).size() == 0)

  run twoOpenersRankFirstTest =
    openers
      .then(createKind(1, EVID)).then(syncHonest)
      .expect(liveness and HONEST.forall(n => hdOf.get(n) == 9)
        and candidates(0).filter(b => b.kind == EVID).size() == 0)
}

// DEC-265's clean-slot spacing, today `H` and the candidate `H / 2`, with a
// due replay at every other position (the worst case). Two equivocators:
// #5 the top at 5, #4 a round opener in T2.
//
// T1 (H1): an honest deviation at 6 opened before the twin of 5 reached
// it. T2 (DEC-476): the round opener at 6 equivocates its fact block, so the
// second conflict sits inside the first round's frozen run.
module lifecycleSlotH {
  import lifecycle(N = 6, BYZ = Set(4, 5), H = 6, OBLIG = 1.to(30), SLOT = 6, LAG = 2, MAX_BLOCKS = 20, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  run base =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(4, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(5, NORMAL))
      .then(equivocate(5))

  run t1 =
    base
      .then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(deliver(0, 6))
      .then(createKind(1, DEV))
      .then(syncHonest).then(sync(4))
      .then(createKind(0, ROUND))
      .then(support(0, 8))
      .then(support(2, 7)).then(support(3, 7)).then(support(4, 7))

  run t2 =
    base
      .then(deliver(0, 5)).then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(syncHonest).then(sync(4))
      .then(createKind(4, ROUND))
      .then(equivocate(7))
      .then(deliver(0, 7)).then(deliver(1, 7)).then(deliver(2, 7)).then(deliver(3, 8))
      .then(syncHonest)
      .then(support(0, 7)).then(support(1, 7)).then(support(2, 7)).then(support(4, 7))

  // Replays at 7..10, the approval evidence at the slot 11: the fact block's
  // first position 12 lies past `s + H` — no fact block at all; #0 stranded.
  run slotHDeviationRunTest =
    t1
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, REPLAY)).then(syncHonest)
      .then(createKind(1, EVID)).then(syncHonest)
      .expect(not(unapprovedBounded)
        and HONEST.forall(n => candidates(n).forall(b => not(isFact(b)))))

  // The round's replays at 7..10 and its approval evidence at 11: the second
  // conflict's fact block at 12 = s₂ + H is penalty-only; #3 on the twin
  // fact block is stranded.
  run slotHFrozenRunTest =
    t2
      .then(createKind(4, REPLAY)).then(syncHonest)
      .then(createKind(4, REPLAY)).then(syncHonest)
      .then(createKind(4, REPLAY)).then(syncHonest)
      .then(createKind(4, REPLAY)).then(syncHonest)
      .then(createKind(4, EVID)).then(syncHonest)
      .then(createKind(0, PEN)).then(syncHonest)
      .expect(not(unapprovedBounded) and hdOf.get(3) == 8)
}

module lifecycleSlotHalf {
  import lifecycle(N = 6, BYZ = Set(4, 5), H = 6, OBLIG = 1.to(30), SLOT = 3, LAG = 2, MAX_BLOCKS = 20, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  run base =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(4, NORMAL)).then(syncHonest).then(sync(4)).then(sync(5))
      .then(createKind(5, NORMAL))
      .then(equivocate(5))

  // T1: one replay at 7, the approval evidence at the slot 8; the top at 9
  // opens the round, which the majority side approves (its replay at 10, its
  // approval evidence at the slot 11) and #0 switches.
  run slotHalfDeviationRunTest =
    base
      .then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(deliver(0, 6))
      .then(createKind(1, DEV))
      .then(syncHonest).then(sync(4))
      .then(createKind(0, ROUND))
      .then(support(0, 8))
      .then(support(2, 7)).then(support(3, 7)).then(support(4, 7))
      .then(createKind(1, REPLAY)).then(syncHonest).then(sync(4))
      .then(createKind(1, EVID)).then(syncHonest).then(sync(4))
      .then(createKind(3, ROUND)).then(syncHonest).then(sync(4))
      .then(support(1, 11)).then(support(2, 11)).then(support(3, 11)).then(support(4, 11))
      .then(createKind(3, REPLAY)).then(syncHonest)
      .then(createKind(3, EVID)).then(syncHonest)
      .expect(unapprovedBounded and HONEST.forall(n => hdOf.get(n) == 13))

  // T2: the round's replay at 7 and its approval evidence at the slot 8; the
  // second conflict's round opens at 9 ≤ s₂ + H − 1, is approved, and #3
  // leaves the twin fact block.
  run slotHalfFrozenRunTest =
    base
      .then(deliver(0, 5)).then(deliver(1, 5)).then(deliver(2, 5)).then(deliver(3, 5)).then(deliver(4, 5))
      .then(syncHonest).then(sync(4))
      .then(createKind(4, ROUND))
      .then(equivocate(7))
      .then(deliver(0, 7)).then(deliver(1, 7)).then(deliver(2, 7)).then(deliver(3, 8))
      .then(syncHonest)
      .then(support(0, 7)).then(support(1, 7)).then(support(2, 7)).then(support(4, 7))
      .then(createKind(4, REPLAY)).then(syncHonest)
      .then(createKind(4, EVID)).then(syncHonest)
      .then(createKind(0, ROUND)).then(syncHonest)
      .then(support(0, 11)).then(support(1, 11)).then(support(2, 11))
      .then(createKind(0, REPLAY)).then(syncHonest)
      .then(createKind(0, EVID)).then(syncHonest)
      .expect(unapprovedBounded and HONEST.forall(n => hdOf.get(n) == 13))
}

// O-052 (amended): the same equivocators with no hold and no rounds. Liveness
// here is `noPermanentSplit and noFreeze` (`unapprovedBounded` is about rounds).
module lifecycleNoHoldTie {
  import lifecycle(N = 5, BYZ = Set(4), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // `tieFreezesTest`'s split: one twin on #0 and #1, the other on #2 and #3.
  // Once both twins reach a node, FR21's tie-break picks the same one
  // everywhere, and the next top extends it.
  run noHoldTieConvergesTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest)
      .then(createKind(2, NORMAL)).then(syncHonest)
      .then(createKind(3, NORMAL)).then(syncHonest).then(sync(4))
      .then(createKind(4, NORMAL))
      .then(equivocate(4))
      .then(deliver(0, 4)).then(deliver(1, 4))
      .then(deliver(2, 5)).then(deliver(3, 5))
      .then(syncHonest)
      .then(createKind(0, NORMAL)).then(syncHonest)
      .expect(HONEST.forall(n => hdOf.get(n) == 6) and noFreeze)
}

module lifecycleNoHoldByz {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // `nestedTwinsFreezeTest`'s first split: the equivocator's twin
  // deviations at 1 on #1 / #3 and on #0 / #2 / #4. Without the hold every
  // node takes the same twin; a member that supported the other one may not
  // support this one (one side per deviation), but a sibling by another
  // rank re-opens the position.
  run noHoldNestedConvergesTest =
    init
      .then(createKind(5, DEV))
      .then(equivocate(1))
      .then(deliver(1, 1)).then(deliver(3, 1))
      .then(deliver(0, 2)).then(deliver(2, 2)).then(deliver(4, 2))
      .then(syncHonest)
      .expect(HONEST.forall(n => hdOf.get(n) == 1) and noFreeze)
}

module lifecycleNoHoldThreeTwins {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 3, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleNoHoldReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(1, 3, 4, 6, 7, 9, 10, 12), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleNoHoldTwoByz {
  import lifecycle(N = 6, BYZ = Set(4, 5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// Controls for the hold-free runs: no equivocation at all (`MAX_TWINS = 1`),
// and the hold-free equivocator with a one-creation delivery lag.
module lifecycleNoTwinControl {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 1, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleNoHoldByzLag1 {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// LAG = 1, with and without the hold: the twin effect alone.
module lifecycleL1HoldTie {
  import lifecycle(N = 5, BYZ = Set(4), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1NoHoldTie {
  import lifecycle(N = 5, BYZ = Set(4), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1HoldByz {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1NoHoldByz {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1HoldThreeTwins {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 3, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1NoHoldThreeTwins {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 3, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1HoldReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(1, 3, 4, 6, 7, 9, 10, 12), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
module lifecycleL1NoHoldReplays {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(1, 3, 4, 6, 7, 9, 10, 12), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleL1NoTwinControl {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 1, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// H = 5: room inside the switch bound for a run and a delivery lag.
module lifecycleH5L1Hold {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleH5L1NoHold {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleH5L1NoTwin {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(), SLOT = 0, LAG = 1, MAX_BLOCKS = 17, MAX_TWINS = 1, DEV_FORM = true, HOLD = true, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// ---- Story 9.2: O-055 (the DEC-200 sibling of a run carrying replays) ----
//
// Hold-free (DEC-503). #4, rank 3 at position 1, deviates and makes the due
// replay at 2 inside its run, then falls silent. Every honest head is the
// replay, not the opener.

// As built (`api/sibling.rs` `sibling_due`: the head is `d1`).
module lifecycleSiblingAsBuilt {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(2), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = false, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  run prefix =
    init
      .then(createKind(4, DEV))
      .then(createKind(4, REPLAY))
      .then(syncHonest)
      .then(support(0, 1)).then(support(2, 1)).then(support(3, 1))

  // The package is complete, but its proposer never closes it: no honest
  // node may create anything (the top's block at 1 is not a head extension,
  // no rank may sibling past `d1`), and nothing is left to support.
  run replayInRunFreezesTest =
    prefix
      .expect(quiescent and HONEST.forall(n => hdOf.get(n) == 2))
}

// The widened precondition (O-055): the head lies in the run open at `p`.
module lifecycleSiblingRun {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(2), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // #2, rank 1 at 1, re-proposes on the run's parent; #0 and #3 (members
  // other than the silent #4) complete its package, its own run carries the
  // replay at 2 and its approval evidence at 3, and every honest node follows.
  run siblingPastTheOpenerConvergesTest =
    init
      .then(createKind(4, DEV))
      .then(createKind(4, REPLAY))
      .then(syncHonest)
      .then(support(0, 1)).then(support(2, 1)).then(support(3, 1))
      .then(createKind(2, DEV)).then(syncHonest)
      .then(support(0, 3)).then(support(3, 3))
      .then(createKind(2, REPLAY))
      .then(createKind(2, EVID)).then(syncHonest)
      .expect(HONEST.forall(n => hdOf.get(n) == 5) and noFreeze)
}

// Random runs, both ways (hold-free, H = 3 and H = 5, replays at every
// position but the slots).
module lifecycleNoHoldReplaysAsBuilt {
  import lifecycle(N = 6, BYZ = Set(5), H = 3, OBLIG = Set(1, 3, 4, 6, 7, 9, 10, 12), SLOT = 0, LAG = 2, MAX_BLOCKS = 17, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = false, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleNoHoldH5Replays {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleNoHoldH5ReplaysAsBuilt {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = false, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// The hold-bearing replay instance as built (for `unapprovedBounded`).
module lifecycleH5ReplaysAsBuilt {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = true, SIB_RUN = false, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set()).*
}

// ---- Story 9.2: O-054 (a due replay with an empty mempool) ----
//
// Hold-free. Positions 1 and 2 have traffic; at 3 a replay is due and the
// mempool is empty; its top, #3, is silent.

module lifecycleQuietUnarmed {
  import lifecycle(N = 5, BYZ = Set(3), H = 5, OBLIG = Set(3), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(3), ARM_DUE = false, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // As built: the grace schedule arms only on an includable transaction, so
  // no fallback rank may make the replay; nothing happens until traffic.
  run silentTopStallsTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest)
      .then(createKind(2, NORMAL)).then(syncHonest)
      .expect(quiescent and HONEST.forall(n => hdOf.get(n) == 2))
}

// The fallback made the quiet replay (its schedule was armed) and fell
// silent; a node whose schedule is unarmed (a restart, or it joined the run
// by a switch) gets no grace rank inside the run: no DEC-200 sibling.
module lifecycleQuietRunUnarmed {
  import lifecycle(N = 5, BYZ = Set(3, 4), H = 5, OBLIG = Set(3), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(3), ARM_DUE = false, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  run silentFallbackStallsTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(4))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(4))
      .then(addBlock(4, mk(B(2), 3, 4, DEV, 0, NOKEY, -1)))
      .then(syncHonest)
      .then(support(0, 3)).then(support(1, 3)).then(support(2, 3))
      .expect(quiescent and HONEST.forall(n => hdOf.get(n) == 3))
}

// The same with O-054 (a): the owed replay arms the schedule inside the run
// too; #0, rank 2 at 3, re-proposes the replay as its DEC-200 sibling, #1 and
// #2 complete its package, and its approval evidence lands at 4.
module lifecycleQuietRunArmed {
  import lifecycle(N = 5, BYZ = Set(3, 4), H = 5, OBLIG = Set(3), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(3), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  run armedSiblingMakesTheReplayTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest).then(sync(4))
      .then(createKind(2, NORMAL)).then(syncHonest).then(sync(4))
      .then(addBlock(4, mk(B(2), 3, 4, DEV, 0, NOKEY, -1)))
      .then(syncHonest)
      .then(support(0, 3)).then(support(1, 3)).then(support(2, 3))
      .then(createKind(0, DEV)).then(syncHonest)
      .then(support(1, 4)).then(support(2, 4))
      .then(createKind(0, EVID)).then(syncHonest)
      .expect(HONEST.forall(n => hdOf.get(n) == 5) and noFreeze)
}

module lifecycleQuietArmed {
  import lifecycle(N = 5, BYZ = Set(3), H = 5, OBLIG = Set(3), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(3), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // O-054 (a): the due replay arms the schedule. #4, rank 1 at 3, makes it
  // in deviation form; #0 and #1 (members: all but #4 and the top #3)
  // complete the package, and its approval evidence lands at 4.
  run armedFallbackMakesTheReplayTest =
    init
      .then(createKind(1, NORMAL)).then(syncHonest)
      .then(createKind(2, NORMAL)).then(syncHonest)
      .then(createKind(4, DEV)).then(syncHonest)
      .then(support(0, 3)).then(support(1, 3))
      .then(createKind(4, EVID)).then(syncHonest)
      .expect(HONEST.forall(n => hdOf.get(n) == 4) and noFreeze)
}

// Random runs: an empty mempool at every due position (replays everywhere
// but the DEC-265 slots, `SLOT = H`), one silent-capable equivocator.
module lifecycleQuietSlotsUnarmed {
  import lifecycle(N = 6, BYZ = Set(5), H = 5, OBLIG = 1.to(30), SLOT = 5, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = 1.to(30).filter(q => q % 5 != 4), ARM_DUE = false, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

module lifecycleQuietSlotsArmed {
  import lifecycle(N = 6, BYZ = Set(5), H = 5, OBLIG = 1.to(30), SLOT = 5, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = 1.to(30).filter(q => q % 5 != 4), ARM_DUE = true, OFF_SEED = Set()).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// ---- Story 9.3: E9-3 / DEC-513 (a balance replay off the active branch) ----
//
// The O-055 setting with position 2 owing a balance replay: #4, rank 3 at 1,
// deviates, makes the replay at 2 and falls silent with its package
// complete; #2 re-proposes on the run's parent (DEC-200). Its run's tip, the
// sibling, lies off #2's active chain (the heavier run of #4 is its head).

// The interim rule: no balance replay off the active branch.
module lifecycleSiblingRunSeedInterim {
  import lifecycle(N = 5, BYZ = Set(4), H = 5, OBLIG = Set(2), SLOT = 0, LAG = 2, MAX_BLOCKS = 14, MAX_TWINS = 1, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set(2)).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze

  // #2's package is complete, but its run can neither replay at 2 (off its
  // active chain) nor close (2 owes a replay): no move of #2's run is left,
  // and every other honest sibling at 1 meets the same position.
  run offChainSeedReplayStallsTest =
    init
      .then(createKind(4, DEV))
      .then(createKind(4, REPLAY))
      .then(syncHonest)
      .then(support(0, 1)).then(support(2, 1)).then(support(3, 1))
      .then(createKind(2, DEV)).then(syncHonest)
      .then(support(0, 3)).then(support(3, 3))
      .expect(complete(B(3)) and ownRunMoves(2) == Set()
        and HONEST.forall(n => hdOf.get(n) == 2))
}

// The exact mechanism (`OFF_SEED = Set()`) is `lifecycleSiblingRun`:
// `siblingPastTheOpenerConvergesTest` makes the same replay off the active
// chain and converges.

// Random runs: every due position owes a balance replay, hold-free, H = 5
// (the exact counterpart is `lifecycleNoHoldH5Replays`).
module lifecycleNoHoldH5ReplaysSeedInterim {
  import lifecycle(N = 6, BYZ = Set(4), H = 5, OBLIG = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16), SLOT = 0, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = Set(), ARM_DUE = true, OFF_SEED = Set(1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16)).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}

// The same with the DEC-265 slots and empty mempools at every due position
// (the exact counterpart is `lifecycleQuietSlotsArmed`).
module lifecycleQuietSlotsArmedSeedInterim {
  import lifecycle(N = 6, BYZ = Set(5), H = 5, OBLIG = 1.to(30), SLOT = 5, LAG = 2, MAX_BLOCKS = 18, MAX_TWINS = 2, DEV_FORM = true, HOLD = false, SIB_RUN = true, QUIET = 1.to(30).filter(q => q % 5 != 4), ARM_DUE = true, OFF_SEED = 1.to(30)).*

  val livenessNoHold: bool = noPermanentSplit and noFreeze
}
