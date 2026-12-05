from hsep import *
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
y = 'S'
def F(j, b): return ap(tower(j, c), tower(b + 1, c), y)
import sys
N = int(sys.argv[1])
for fam, f in [('2n,n', lambda n: (F(2*n, n), F(n, n))), ('n+1,n', lambda n: (F(n+1, n), F(n, n))), ('n,n+1', lambda n: (F(n, n+1), F(n, n)))]:
    for n in list(range(1, 9)) + [16, 32, N]:
        sep._tab.clear(); t1, t2 = f(n); t0 = time.time()
        print(fam, n, hsep(t1, t2, maxdepth=200, tmax=2, budget=60), f'{time.time()-t0:.1f}s', flush=True)
