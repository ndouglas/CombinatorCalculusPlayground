from sk2 import *
# BFS all reducts to depth d; print terms with unapplied count <= 4
from collections import deque
seen={CY:0}; q=deque([CY])
while q:
    t=q.popleft(); d=seen[t]
    if d>=7: continue
    for r in reductsD(t):
        if r not in seen and size(r)<300: seen[r]=d+1; q.append(r)
print(len(seen))
for t,d in seen.items():
    u,a=ycount(t)
    if u<=3: print(d,u,a,show(t))
