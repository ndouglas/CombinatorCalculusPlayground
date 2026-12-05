# E7: same-b sawtooth readers F(j,b) = T_j c (T_{b+1} c) S: direct ladder fails (E6); hnf-lifted separation (C33').
import sys
import hsep as H
from lib import *
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F = lambda j, b: ap(tower(j, c), tower(b + 1, c), 'S')
for fam, f in [('j+1 vs j, b=1', lambda n: (F(n + 1, 1), F(n, 1))), ('2n vs n, b=n', lambda n: (F(2 * n, n), F(n, n)))]:
    for n in [1, 2, 3, 4, 6, 8, 12, 16, 24, 32]:
        sep._tab.clear(); t1, t2 = f(n); t0 = time.time()
        print(fam, n, H.hsep(t1, t2, maxdepth=200, tmax=3, use_base='every', budget=200), f'{time.time()-t0:.1f}s', flush=True)
