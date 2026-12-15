#!/bin/bash
# O-052 check (1): the reversal-depth sweep behind the register's numbers.
# Writes one JSON line per (N, coalition share, honest tx/block, seed) to results.jsonl
# and prints the table (P(j >= d) per coalition top, the largest j).
cd "$(dirname "$0")"
: > results.jsonl
for N in 30 100 300; do for F in 0.1 0.2 0.3 0.4; do for T in 3 18; do for S in 1 2 3; do
  echo "$N $F $T $S"
done; done; done; done | xargs -P 8 -n 4 sh -c 'python3 twin_reversal.py $0 $1 $2 $3' >> results.jsonl
python3 - <<'PY'
import json, collections
R = collections.defaultdict(list)
for l in open("results.jsonl"):
    r = json.loads(l); R[(r["N"], r["frac"], r["T"])] += [j for L, j in r["d"]]
print("N    share T  | points P(j>=1) P(j>=3) P(j>=5) P(j>=8) max j")
for k in sorted(R):
    d = R[k]; n = len(d); p = lambda x: sum(1 for j in d if j >= x) / n
    print(f"{k[0]:<5}{k[1]:<6}{k[2]:<3}| {n:6d} {p(1):.3f}   {p(3):.3f}   {p(5):.4f}  {p(8):.4f}  {max(d)}")
PY
