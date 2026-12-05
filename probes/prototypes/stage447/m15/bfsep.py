# BFS hnf-shape separator (sound, C33'): explore pairs of corresponding hnf components breadth-first;
# an arity mismatch of head normal forms (S / S a / S a b) at some position is a separation of reducts
# (the sets {S}, {S w}, {S w v} lifted through the hnf contexts are closed and regular).  Also optional base ladder.
from collections import deque
from lib import *
from hsep import hnf, base
def bfsep(t1, t2, maxdepth=200, maxnodes=3000, base_at=(), tmax=3):
    seen = set(); q = deque([(t1, t2, 0, '')])
    n = 0
    while q:
        a, b, d, path = q.popleft()
        if a == b or (a, b) in seen: continue
        seen.add((a, b)); n += 1
        if n > maxnodes: return ('FAIL-nodes', n)
        if d in base_at:
            r = base(a, b, tmax)
            if r: return r + (d, path)
        u1, _ = hnf(a, cap=400, maxspine=400); u2, _ = hnf(b, cap=400, maxspine=400)
        if u1 is None or u2 is None: continue
        x1 = spine(u1)[1]; x2 = spine(u2)[1]
        if len(x1) != len(x2): return ('SEP', 'arity %d/%d' % (len(x1), len(x2)), 1, d, path)
        if d >= maxdepth: continue
        for i, (x, y) in enumerate(zip(x1, x2)):
            q.append((x, y, d + 1, path + str(i)))
    return ('FAIL-exhausted', n)
