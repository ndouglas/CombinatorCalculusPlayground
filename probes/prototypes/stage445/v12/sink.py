import inf as I
from sk2 import *
W = 4; LV = 6
per = {}
seen = set()
def go(t, lv):
    if lv == 0 or (t, lv) in seen: return
    seen.add((t, lv))
    u, a = ycount(t)
    r = I.headinfo(t, head_stepD, W)
    kind = r[0] if r[0] != 'hnf' else 'hnf:' + r[1]
    k = (LV - lv, kind, u > 0)
    per[k] = per.get(k, 0) + 1
    kids = r[2] if r[0] == 'hnf' else (r[1] if r[0] == 'spine' else [])
    for c in kids: go(c, lv - 1)
go(CY, LV)
for k in sorted(per): print('level', k[0], k[1], 'has unapplied Y' if k[2] else 'Y-free(unapplied)', per[k])
