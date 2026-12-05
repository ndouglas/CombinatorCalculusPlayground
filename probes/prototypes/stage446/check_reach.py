# (A) every peel-reachable node from C[Y] is Good, peel's claimed chains are real delta head steps, split heads in P.
import sys
from collections import deque, Counter
from grammar import *
BUDGET = int(sys.argv[1])
root = parse(CYs); D0 = heads(root, 5)
assert D0 == mk('Y', [A(Q(0), Q(1)), A(Q(1), A(Q(0), Q(1)))])
q = deque([(D0, 0)]); seen = set(); cases = Counter(); n = 0; maxd = 0; maxj = 0; bad = 0
while q and n < BUDGET:
    D, d = q.popleft()
    if D in seen: continue
    seen.add(D); n += 1; maxd = max(maxd, d)
    if not Good(D): bad += 1; print('NOT GOOD', AB.show(D)); continue
    cs, k, D2, kind, data = peel(D)
    cases[cs] += 1
    if heads(D, k) != D2: bad += 1; print('CHAIN MISMATCH', cs, AB.show(D))
    if kind == 'J': continue
    if kind == 'hnf':
        kids = data
        if D2 != mk(S, kids): bad += 1; print('HNF MISMATCH', cs)
    else:
        E, c = data
        if A(E, c) != D2: bad += 1; print('SPLIT MISMATCH')
        if not Pform(E): bad += 1; print('E not in P', cs, AB.show(E))
        kids = [E, c]
    for kk in kids:
        if not Good(kk): bad += 1; print('CHILD NOT GOOD', cs, AB.show(kk)); continue
        q.append((kk, d + 1))
for t in seen:
    for x in [t]:
        pass
print('nodes', n, 'maxdepth', maxd, 'bad', bad, 'maxQ', max((int(s[1:]) for s in [] ), default=None))
for k, c in sorted(cases.items()): print(' ', k, c)
