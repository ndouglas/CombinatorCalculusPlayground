# E1: Stage 443 sawtooth twin pairs at large (j, b): G0 budget curve
from lib import *
P = {'P1': ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),
     'P3': ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))')}
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
for name, (y1, y2) in P.items():
    for (j, b) in [(0,0),(0,32),(0,64),(0,128),(16,16),(32,32),(64,64),(128,0),(128,128)]:
        t1 = ap(tower(j, c), tower(b+1, c), parse(y1)); t2 = ap(tower(j, c), tower(b+1, c), parse(y2))
        print(name, j, b, g0(t1, t2), flush=True)
