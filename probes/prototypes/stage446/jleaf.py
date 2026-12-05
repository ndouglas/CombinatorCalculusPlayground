from collections import deque, Counter
from grammar import *
def hasY(t):
    if t == 'Y': return True
    if isinstance(t, str): return False
    return hasY(t[0]) or hasY(t[1])
D0 = heads(parse(CYs), 5); q = deque([D0]); seen = set(); n = 0; js = Counter(); maxq = 0
while q and n < 100000:
    D = q.popleft()
    if D in seen: continue
    seen.add(D); n += 1
    cs, k, D2, kind, data = peel(D)
    if kind == 'J': js[(AB.show(D), hasY(D))] += 1; continue
    q.extend(data if kind == 'hnf' else list(data))
    h, a = bspine(D)
    if isinstance(h, tuple): maxq = max(maxq, h[1])
print(js, 'max head Q index', maxq)
