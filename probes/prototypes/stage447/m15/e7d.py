# E7d: base certificate (F(n,n), F(0,n)) with the K3Wall abstraction and larger caps.
import sys
from lib import *
from sep import Abs, complete, subterms, is_nf
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F = lambda j, b: ap(tower(j, c), tower(b + 1, c), 'S')
for n in map(int, sys.argv[1:]):
    sep._tab.clear(); t1, t2 = F(n, n), F(0, n); t0 = time.time()
    E = subterms(t1, set()) | subterms(t2, set())
    Wall = sorted([u for u in E if not isinstance(u, str) and is_nf(u)], key=lambda u: -size(u))[:8]
    try:
        D, SV, q1, q2, ns, nt, it = complete(t1, t2, Abs(3, E, Wall), maxst=20000, maxtr=400000, tmax=400, maxcf=20_000_000)
        rp = reach_pairs(D, SV, tmax=400)
        if (q1, q2) in rp: print(n, 'merged', ns, nt, flush=True); continue
        print(n, 'SEP?', ns, nt, check(D, SV, q1, q2, t1, t2), f'{time.time()-t0:.1f}s', flush=True)
    except Cap as e:
        print(n, 'cap', e, f'{time.time()-t0:.1f}s', flush=True)
