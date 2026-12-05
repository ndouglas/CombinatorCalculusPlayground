# Independent checker for a completed automaton: states are opaque hashables; one leaf rule S -> SV.
import sys, pickle
sys.setrecursionlimit(10000)
from sk import parse, T1, T2, TW1, TW2
d = pickle.load(open(sys.argv[1], 'rb'))
D = d['D']; q1 = d['q1']; q2 = d['q2']
SV = ('S', 'S', False, False)
states = set()
for (p, q), rs in D.items(): states |= {p, q} | set(rs)
print('states', len(states), 'transitions', sum(len(v) for v in D.values()))
def run(t):
    if t == 'S': return {SV}
    a = run(t[0]); b = run(t[1]); out = set()
    for x in a:
        for y in b: out |= D.get((x, y), set())
    return out
assert q1 in run(T1), 't1 not accepted'; assert q2 in run(T2), 't2 not accepted'
print('t1 -> q1, t2 -> q2: ok')
# compatibility
byres = {}
for (p, q), rs in D.items():
    for r in rs: byres.setdefault(r, []).append((p, q))
bad = 0; nconf = 0
for q, ins in byres.items():
    for (p1, qz) in ins:
        for (p2, qy) in byres.get(p1, []):
            for (p3, qx) in byres.get(p2, []):
                if p3 != SV: continue
                nconf += 1
                ok = any(q in D.get((a, b), ()) for a in D.get((qx, qz), ()) for b in D.get((qy, qz), ()))
                if not ok: bad += 1
print('S-configurations', nconf, 'incompatible', bad)
# disjointness: pairs of states reachable by a common term
reach = {(SV, SV)}; changed = True
while changed:
    changed = False; lst = list(reach)
    for (a, a2) in lst:
        for (b, b2) in lst:
            for r in D.get((a, b), ()):
                for r2 in D.get((a2, b2), ()):
                    if (r, r2) not in reach: reach.add((r, r2)); changed = True
print('common-term pairs', len(reach), 'L(q1) ∩ L(q2) nonempty:', (q1, q2) in reach)
