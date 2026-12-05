from peel import *
from collections import deque
root = parse(CYs); t = root
for _ in range(5): t = head_step(t)
q = deque([t]); seen = set(); n = 0; shown = Counter()
while q and n < 3000:
    D = q.popleft()
    if D in seen: continue
    seen.add(D); n += 1
    r = peel(D)
    if r[0] == 'J': continue
    if r[3] in ('Y2!', 'S3/S3', 'Y2', '') and shown[r[3]] < 3:
        shown[r[3]] += 1; print(r[3], '|', AB.show(D, 250))
    q.extend(r[2] if r[0] == 'hnf' else list(r[2]))
