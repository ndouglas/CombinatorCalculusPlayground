from lib import *
from sep import ladder
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
y = 'S'
def F(j, b): return ap(tower(j, c), tower(b + 1, c), y)
for p, q in [((0,0),(0,1)), ((0,0),(1,0)), ((1,1),(2,2)), ((0,1),(1,0))]:
    t1, t2 = F(*p), F(*q)
    print(p, q, show(t1), '|', show(t2))
    print('  G', gladder(t1, t2, hs=(0,1,2,3,4), tmax=10)[:2])
    print('  V', ladder(t1, t2, maxst=3000, tmax=10)[:2], flush=True)
    # LO trajectories: print first 12 head shapes
    for t in (t1, t2):
        u = t
        for k in range(8):
            h = head_step(u)
            if h is None: break
            u = h
        print('   head8:', show(u)[:200])
