import sys, time
from sep import *
import sep
def allterms(n):
    if n == 1: return ['S']
    out = []
    for k in range(1, n):
        for a in allterms(k):
            for b in allterms(n - k): out.append(A(a, b))
    return out
lines = [l for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2]):int(sys.argv[3])]
for idx, l in enumerate(lines):
    a, b, lab = [x.strip() for x in l.split('|')]
    t1, t2 = parse(a), parse(b)
    E0 = subterms(t1, set()) | subterms(t2, set())
    res = []
    for M in (4, 5, 6):
        EM = E0 | set(u for n in range(1, M + 1) for u in allterms(n))
        for K in (1, 2, 3):
            ab = Abs(K, EM, [])
            t0 = time.time()
            try:
                D, SV, q1, q2, ns, nt, it = complete(t1, t2, ab, tmax=10)
                ok = q1 != q2 and (q1, q2) not in reach_pairs(D, SV)
                res.append(f'M{M}K{K}:{"SEP" if ok else "m"}{ns}/{nt}')
            except Cap as e:
                res.append(f'M{M}K{K}:cap')
    print(int(sys.argv[2]) + idx, ' '.join(res), flush=True)
