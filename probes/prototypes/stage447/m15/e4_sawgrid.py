# E4: numeral-reading family F(j, b, y) = T_j c (T_{b+1} c) y (Stage 443 sawtooth, no twin): are distinct grid points
# convertible?  G0 separation (sound certificate) on every pair of grid points, for several fixed y.
from lib import *
import itertools
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
ys = {'P1a': parse('S (S (S S) S) (S S S)'), 'S': 'S', 'SS': A(S, S), 'c': c}
K = 6
for yn, y in ys.items():
    pts = [(j, b) for j in range(K) for b in range(K)]
    T = {p: ap(tower(p[0], c), tower(p[1] + 1, c), y) for p in pts}
    res = {}
    for p, q in itertools.combinations(pts, 2):
        r = g0(T[p], T[q], tmax=20)
        if r[0] != 'SEP':
            r1 = g0(T[p], T[q], h=1, tmax=20)
            r = r if r1[0] != 'SEP' else ('SEP-G1',) + r1[1:]
        res[(p, q)] = r[0]
    bad = [(p, q, v) for (p, q), v in res.items() if not v.startswith('SEP')]
    mx = max((v for v in res.values()), key=len)
    print(yn, 'pairs', len(res), 'separated', sum(v.startswith('SEP') for v in res.values()), 'unseparated', bad[:10], flush=True)
