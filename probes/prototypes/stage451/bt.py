from base import *
import sys
def hnf(t, cap=300, szcap=200000):
    for k in range(cap):
        v = head_step(t)
        if v is None: return t, k
        if size(v) > szcap: return None, k
        t = v
    return None, cap
def tree(t, d, ind=''):
    h, k = hnf(t)
    if h is None:
        print(ind + f'NOHNF?({k}) size={size(t)} : {show(t) if size(t)<60 else "..."}'); return
    xs = spine(h)
    print(ind + f'S/{len(xs)} after {k} steps')
    if d == 0: return
    for x in xs: tree(x, d - 1, ind + '  ')
for s in sys.argv[1:]:
    print('==', s); tree(parse(s), 12)
