# Stage 407b: THE SPARSE NON-HALTING SETS. Four template survivors (stage407_census_summary.out) have NO unknown
# point on [0,24]² and an irregular, sparse certified-divergent set:
#   D A D A (C C C) (S (C C)),  D A D A (C (C C C)) (C S C),  D A D D (C (C C C)) (C S C),  D A D A (C C S) (C (C C C))
# Enlarged here to d ≤ DM, a ≤ AM (fuel FUEL): the N-set is listed row by row, with summary statistics, to see
# whether it follows a curve (non-semilinear?) or is dance-like (σ₁-dance-style chaotic arithmetic, Stage 399).
# Usage: python3 probes/stage407_sparse.py 200 30 50000
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *
DM, AM, FUEL = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
NAMES = ['D A D A (C C C) (S (C C))', 'D A D A (C (C C C)) (C S C)', 'D A D D (C (C C C)) (C S C)',
         'D A D A (C C S) (C (C C C))']
ONLY = sys.argv[4].split(',') if len(sys.argv) > 4 else None
def totree(x): return tuple(totree(y) for y in x) if isinstance(x, list) else x
TREES = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stage407_census_tmpl4.jsonl')):
    try: r = json.loads(line)
    except ValueError: continue
    if r['t'] in NAMES: TREES[r['t']] = totree(r['tree'])
t0 = time.time()
for i, name in enumerate(NAMES):
    if ONLY and str(i) not in ONLY: continue
    t = TREES[name]
    print(f"\n== {name}   d = 0..{DM}, a = 0..{AM}, fuel {FUEL}", flush=True)
    hp = [Heap()]; tot = {'H': 0, 'N': 0, 'U': 0}; Npts = []
    for d in range(DM + 1):
        row = ''
        for a in range(AM + 1):
            if len(hp[0].L) > 300000: hp[0] = Heap()
            row += normalize(hp[0], build(hp[0], t, {'A': a, 'D': d}), FUEL, 10 * FUEL)[0]
        for f in 'HNU': tot[f] += row.count(f)
        Ns = [a for a, f in enumerate(row) if f == 'N']; Us = [a for a, f in enumerate(row) if f == 'U']
        Npts += [(a, d) for a in Ns]
        print(f"  d={d:3d} N at a ∈ {Ns}" + (f"   U at {Us}" if Us else ''), flush=True)
    print(f"  totals {tot}; #N rows non-empty {len({d for a, d in Npts})}; max a in N {max([a for a, d in Npts] or [0])}"
          f"  [{time.time()-t0:.0f}s]", flush=True)
