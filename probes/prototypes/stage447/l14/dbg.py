import sys
from sep import *
l = open(sys.argv[1]).readlines()[int(sys.argv[2])]
a, b, lab = [x.strip() for x in l.split('|')]
t1, t2 = parse(a), parse(b)
K = int(sys.argv[3])
E = subterms(t1, set()) | subterms(t2, set())
ab = Abs(K, E, [])
D, SV, q1, q2, ns, nt, it = complete(t1, t2, ab, tmax=60)
print('states', ns, 'trans', nt, 'q1', q1, 'q2', q2)
# witness search over pairs
wit = {(SV, SV): 'S'}; ch = True
while ch and (q1, q2) not in wit:
    ch = False
    L = list(wit.items())
    for (x, x2), w in L:
        for (y, y2), w2 in L:
            for c in D.get((x, y), ()):
                for c2 in D.get((x2, y2), ()):
                    if (c, c2) not in wit: wit[(c, c2)] = A(w, w2); ch = True
print('witness', show(wit[(q1, q2)]) if (q1, q2) in wit else None)
print('t1 runs', sorted(runs(D, SV, t1))[:10], 't2 runs', sorted(runs(D, SV, t2))[:10])
for (p, q), rs in D.items():
    if q1 in rs or q2 in rs: print('into q1/q2:', p, q, rs & {q1, q2})
for (p, q), rs in D.items():
    if 7 in rs or 10 in rs: print('into 7/10:', p, q, rs & {7, 10})
