# E5: budget curves on numeral-pair families of the sawtooth reader F(j,b,y) = T_j c (T_{b+1} c) y:
# (F(2n,n), F(n,n)) and (F(n+1,n), F(n,n)), y = S, n = 1..N.  Full ladder (G0-G4 then value ladder).
import sys
from lib import *
from sep import ladder
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
y = parse(sys.argv[2]) if len(sys.argv) > 2 else 'S'
def F(j, b): return ap(tower(j, c), tower(b + 1, c), y)
N = int(sys.argv[1])
for fam, f in [('2n,n', lambda n: (F(2*n, n), F(n, n))), ('n+1,n', lambda n: (F(n+1, n), F(n, n))), ('n,n+1', lambda n: (F(n, n+1), F(n, n)))]:
    for n in range(1, N + 1):
        sep._tab.clear()
        t1, t2 = f(n)
        t0 = time.time()
        v, lev, log = gladder(t1, t2, hs=(0, 1, 2), tmax=10)
        if v == 'FAIL':
            v, lev, log = ladder(t1, t2, maxst=6000, tmax=20)
        st = [x for x in log if x[0] == lev][0][2:4] if lev else None
        print(fam, n, v, lev, st, f'{time.time()-t0:.1f}s', flush=True)
