import sys, json, itertools
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_inv import *
K = int(sys.argv[2])
ys = [json.loads(l)['y'] for l in open(sys.argv[1])]
st = {}
for y in ys:
    ry, l = C.sym_round(y); cx = Ctx(y, l, K)
    st[y] = (cx.stream('W0', [], K), cx.stream('Z', cx.slots('W0'), K), len(l))
def sep(a, b):
    for i, (x, z) in enumerate(zip(a, b)):
        if not compat_set(x, z): return i
    return None
bad = 0; n = 0; cross = 0
for y1, y2 in itertools.combinations(ys, 2):
    if st[y1][2] != st[y2][2]: continue
    n += 1
    if sep(st[y1][0], st[y2][0]) is not None or sep(st[y1][1], st[y2][1]) is not None: bad += 1
    if sep(st[y1][0], st[y2][1]) is not None: cross += 1
print('pairs', n, 'false separations of convertible pairs', bad, 'W0(y1) vs W1(y2) separated', cross, 'peakMB', round(peak_mb()))
