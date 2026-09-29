# Stage 407b: THE CENSUS WITNESSES, re-verified on a larger grid with more fuel. From stage407_census_summary.out:
#   comparators (the only survivors of 427k families with NO unknown point on [0,24]²):
#     A D D (S (C C) C)   H ⇔ a ≥ d        A D D (C (S S C))   H ⇔ a ≥ d − 1
#     A A D (S (C C) C)   H ⇔ a ≤ d + 1    A A D (C (S S C))   H ⇔ a ≤ d + 2
#   natural slope-2 witnesses (7 leaves, U-rich): the certified-divergent set is a line of slope 2 —
#     A D D (S C) C D      (H region reaching up to a = 2d + 2, N on a = 2d + 3)
#     A A D (S S C D)      (N exactly on a = 2d + 1 above the diagonal)
#     A D A (S S C D)      (N on a = 2d)       A D A (S C (C A))   (N on a = 2d + 4)
# Each row d is printed; per family: counts, and for each d the H-set summarized as intervals, plus the N-set.
# Holes: A = N_a, D = N_d (σ₁ numerals); fates H / N (certified, stage407_lib) / U (fuel FUEL, cap CAP).
# Usage: python3 probes/stage407_natural.py 30 70 200000
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *
DM, AM, FUEL = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
CAP = 10 * FUEL
NAMES = ['A D D (S (C C) C)', 'A D D (C (S S C))', 'A A D (S (C C) C)', 'A A D (C (S S C))',
         'A D D (S C) C D', 'A A D (S S C D)', 'A D A (S S C D)', 'A D A (S C (C A))']
import json
def totree(x): return tuple(totree(y) for y in x) if isinstance(x, list) else x
TREES = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stage407_census_gen7.jsonl')):
    r = json.loads(line)
    if r['t'] in NAMES: TREES[r['t']] = totree(r['tree'])
assert all(render(TREES[n]) == n for n in NAMES), [n for n in NAMES if n not in TREES]
def intervals(xs):
    out = [];
    for x in xs:
        if out and out[-1][1] == x - 1: out[-1][1] = x
        else: out.append([x, x])
    return ','.join(f"{a}" if a == b else f"{a}-{b}" for a, b in out)
t0 = time.time()
for name in NAMES:
    t = TREES[name]
    print(f"\n== {render(t)}   ({leaves(t)} leaves)   d = 0..{DM}, a = 0..{AM}, fuel {FUEL}", flush=True)
    hp = [Heap()]; tot = {'H': 0, 'N': 0, 'U': 0}
    for d in range(DM + 1):
        row = ''
        for a in range(AM + 1):
            if len(hp[0].L) > 300000: hp[0] = Heap()
            row += normalize(hp[0], build(hp[0], t, {'A': a, 'D': d}), FUEL, CAP)[0]
        for f in 'HNU': tot[f] += row.count(f)
        H = [a for a, f in enumerate(row) if f == 'H']; N = [a for a, f in enumerate(row) if f == 'N']
        print(f"  d={d:2d} {row}   H: {intervals(H)}   N: {intervals(N)}")
    print(f"  totals {tot}  [{time.time()-t0:.0f}s]", flush=True)
