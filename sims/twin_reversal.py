"""O-052 check (1): a twin without the FR70 hold -- how deep can a coalition reverse?
Run: python3 twin_reversal.py N share honest_tx_per_block seed  (or twin_reversal_sweep.sh)
AR-020 vote model: FR37 steps (1) interest min(floor(av*vi/vs), vs), (2) one vote_scale credit per
named target, (3) creator reset, (4) DEC-178 liveness credit ceil(vs/vi) to the creator of s-H
(unless it creates s). Creator = argmax(av, -id); value of a normal block = creator's av after (1).
Public chain: honest blocks carry T uniform votes; coalition blocks behave honestly (AR-020's better
strategy). At every public position where a coalition member is top, the member equivocates: x public,
x' private; the private branch is built instantly while a member stays top, its blocks crediting the
coalition members nearest the top (up to CAP distinct targets per block); honest nodes gain interest only.
Reversal depth j = the most public blocks after x that a revealed private branch still outweighs
(V_priv >= V_pub(x..x+j): a tie goes to the attacker, it picks the tip size), capped at H - 1 (FR58)."""
import random, sys, json
VS, VI, H, CAP = 1000, 100, 50, 18
LC = -(-VS // VI)

def step(av, creator_hist, s, votes):
    n = len(av)
    for i in range(n):
        if av[i]:
            av[i] += min(av[i] * VI // VS, VS)
    c = max(range(n), key=lambda i: (av[i], -i))
    val = av[c]
    for t in set(votes(c)):
        av[t] += VS
    av[c] = 0
    if s >= H:
        old = creator_hist[s - H]
        if old != c:
            av[old] += LC
    creator_hist.append(c)
    return c, val

def run(N, frac, T, blocks, warm, seed):
    rnd = random.Random(seed)
    coal = set(range(N - max(2, round(frac * N)), N))       # highest ids: they lose ties (conservative)
    av = [0] * N
    hist = []
    pub_c, pub_v, depths = [], [], []
    states = {}
    for s in range(blocks):
        top = max(range(N), key=lambda i: (av[i], -i))
        if s >= warm and top in coal and s + H < blocks:
            states[s] = (av[:], hist[:])
        c, v = step(av, hist, s, lambda c: [rnd.randrange(N) for _ in range(T)])
        pub_c.append(c); pub_v.append(v)
    for s, (a0, h0) in states.items():
        a, h = a0[:], h0[:]
        vpriv, L = 0, 0
        while L < H:
            top = max(range(N), key=lambda i: (a[i], -i))
            if top not in coal:
                break
            def cv(c):
                m = sorted((i for i in coal if i != c), key=lambda i: (-a[i], i))
                return m[:CAP]
            _, v = step(a, h, s + L, cv)
            vpriv += v; L += 1
        vpub, j = 0, -1
        while j + 1 < H and s + j + 1 < len(pub_v) and vpub + pub_v[s + j + 1] <= vpriv:
            j += 1; vpub += pub_v[s + j]
        depths.append((L, j))          # j = blocks after x the reveal still overturns (-1: not even x)
    return depths

if __name__ == "__main__":
    N, frac, T, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    d = run(N, frac, T, blocks=6000, warm=1500, seed=seed)
    print(json.dumps({"N": N, "frac": frac, "T": T, "seed": seed, "d": d}))
