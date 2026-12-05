from bfsep import *
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F = lambda j, b: ap(tower(j, c), tower(b + 1, c), 'S')
for n in [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]:
    sep._tab.clear(); t0 = time.time()
    print('2n vs n', n, bfsep(F(2 * n, n), F(n, n), maxdepth=6 * n + 20), f'{time.time()-t0:.1f}s', flush=True)
for n in [1, 4, 16, 64]:
    sep._tab.clear(); t0 = time.time()
    print('n+1 vs n, b=1', n, bfsep(F(n + 1, 1), F(n, 1), maxdepth=6 * n + 20), f'{time.time()-t0:.1f}s', flush=True)
