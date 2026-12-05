import sys, json, collections
from gf import *
rows = [l.rstrip('\n').split(' | ') for l in open('ex32b.txt')]
combos = [(0,0),(0,1),(1,0),(0,2),(1,2),(2,0),(2,2),(3,0)]
res = collections.Counter()
for i, (a, b, lab) in enumerate(rows):
    t, u = SP.parse(a), SP.parse(b)
    out = {}
    # (1) GF without flags (G_h x exact twin tags)
    out['GF-noflags'] = any(attempt(t, u, h, K, EY, [], tmax=10)['r'] == 'SEP' for (h, K) in combos)
    # (2) plain G_h, h<=4
    bud = SP.Budget(g_maxst=20000, maxtr=400000, maxcf=10**8, tmax=10)
    ok = False
    for h in range(5):
        try:
            C, sv, q1, q2 = SP._g_complete(t, u, h, bud)
        except SP.Cap:
            continue
        if q1 != q2:
            ce = C.cert(sv, q1, q2, 'G')
            if (q1, q2) not in set(ce.reach) and SP.check(ce, t, u): ok = True; break
    out['G0..G4'] = ok
    # (3) value abstraction alone K=0,1,2 with flags
    out['V-K0..2'] = any(attempt(t, u, 0, K, EY, [Y1, Y2], tmax=10, kind='v')['r'] == 'SEP' for K in (0, 1, 2))
    # (4) GF with tags restricted to {Y1,Y2} only (flags need tags for Y_i)
    out['GF-tagsYonly'] = any(attempt(t, u, h, K, {Y1, Y2, S}, [Y1, Y2], tmax=10)['r'] == 'SEP' for (h, K) in combos)
    for k, v in out.items(): res[(k, v)] += 1
    print(i, out, flush=True)
print(sorted(res.items()))
