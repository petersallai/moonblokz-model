#!/usr/bin/env python3
"""Turns random traces of `markLateW6` into the restart corpus of
`moonblokz-blockchain` (`src/api/tests/restart_corpus.txt`).

    for seed in 1 2 3 4 5 6 7 8 9 a b c; do
        quint run blocktree.qnt --main markLateW6 --invariant markRules \\
            --max-steps 44 --max-samples 300 --n-traces 300 --seed 0x99$seed \\
            --backend=rust --out-itf "DIR/$seed-{seq}.itf.json"
    done
    python3 corpus/restart_corpus.py DIR > restart_corpus.txt

Every state of a trace is a point at which the node can crash: `disk` and
`marked` are what a restart finds. The expected tree and pick are not computed
here: the model's own `restartTree` and `restartPick` are evaluated in the
Quint REPL.

One line per case: the id of the picked block (-1: none), then one field per
block on disk, `id:parent:sequence:value:size:hash:marked:kept`.
"""
import glob
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

W, H = 6, 3
BOUND, FREE = 60, 12  # cases the marks are likely to decide, and others


def plain(x):
    if isinstance(x, dict):
        if "#set" in x:
            return [plain(y) for y in x["#set"]]
        if "#tup" in x:
            return tuple(plain(y) for y in x["#tup"])
        if "#bigint" in x:
            return int(x["#bigint"])
        return {k: plain(v) for k, v in x.items()}
    return x


def literal(b):
    path = ", ".join(f"({i}, {s})" for i, s in sorted(b["path"]))
    fields = ", ".join(f"{k}: {b[k]}" for k in
                       ("id", "parent", "seq", "value", "size", "hash", "creator", "cum"))
    return f"{{ {fields}, path: Set({path}) }}"


def points(directory):
    seen = set()
    for name in sorted(glob.glob(f"{directory}/*.itf.json")):
        for state in json.load(open(name))["states"]:
            state = {k.split("::")[-1]: v for k, v in state.items()}
            disk = sorted(plain(state["disk"]), key=lambda b: b["id"])
            marked = sorted(plain(state["marked"]))
            key = json.dumps([disk, marked], sort_keys=True, default=str)
            top = max((b["seq"] for b in disk if b["id"] in marked), default=-1)
            parents = {b["parent"] for b in disk}
            forks = sum(b["id"] not in parents for b in disk) > 1
            if key not in seen and forks and top + 1 >= W - 1:
                seen.add(key)
                yield disk, marked, top


def below_the_bound(disk, marked, top):
    """Whether a block above the root visibly does not descend from it. It only
    selects the points worth an evaluation; it decides no expected value."""
    if top < W - 1:
        return False
    by_id = {b["id"]: b for b in disk}

    def at(b, seq):
        while b and b["seq"] > seq:
            b = by_id.get(b["parent"])
        return b and b["id"]

    roots = {at(b, top - H) for b in disk if b["seq"] == top and b["id"] in marked}
    return any(b["seq"] > top - H and at(b, top - H) not in roots | {None} for b in disk) \
        and None not in roots


def spread(points, count):
    return points[::max(1, len(points) // count)][:count]


def evaluate(cases):
    # One REPL takes several cases: it compiles the module once.
    with ThreadPoolExecutor(6) as pool:
        parts = list(pool.map(evaluate_part, [cases[i::6] for i in range(6)]))
    return [parts[i % 6][i // 6] for i in range(len(cases))]


def evaluate_part(cases):
    lines = []
    for disk, marked, top in cases:
        d = "Set(" + ", ".join(map(literal, disk)) + ")"
        m = "Set(" + ", ".join(map(str, marked)) + ")"
        t = f"restartTree({d}, {m}, {top})"
        lines.append(f"({t}.map(b => b.id), restartPick({t}, {top}).id, restartPick({d}, -1).id)\n")
    out = subprocess.run(["quint", "-r", "blocktree.qnt::markLateW6"], input="".join(lines),
                         capture_output=True, text=True, check=True).stdout
    answers = re.findall(r"\(\s*Set\(([-0-9,\s]*)\),\s*(-?\d+),\s*(-?\d+)\s*\)", out)
    assert len(answers) == len(cases), (len(answers), len(cases), out[-2000:])
    return [({int(i) for i in ids.split(",") if i.strip()}, int(pick), int(free))
            for ids, pick, free in answers]


def main():
    cases = list(points(sys.argv[1]))
    likely = [c for c in cases if below_the_bound(*c)]
    others = [c for c in cases if not below_the_bound(*c)]
    chosen = spread(likely, BOUND) + spread(others, FREE)
    decided = 0
    for (disk, marked, _), (kept, pick, unbound) in zip(chosen, evaluate(chosen)):
        decided += len(kept) < len(disk) or pick != unbound
        print(" ".join([str(pick)] + [
            ":".join(map(str, (b["id"], b["parent"], b["seq"], b["value"], b["size"], b["hash"],
                               int(b["id"] in marked), int(b["id"] in kept)))) for b in disk]))
    print(f"{len(cases)} points, {len(likely)} likely, {len(chosen)} written, "
          f"{decided} decided by the marks", file=sys.stderr)


main()
