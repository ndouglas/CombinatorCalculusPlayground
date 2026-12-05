# INF prefixes by head reduction + permanent-item extraction (empirical permanence criterion).
import sys
from sk2 import *
FUEL = 3000; CAP = 200000; MARGIN = 20
memo = {}
stats = {'heads': 0, 'maxsteps': 0, 'unsure': 0}
def headinfo(t, hs, need):
    """head-reduce t; return ('hnf', head, args) or ('spine', items list bottom-first of length>=need)"""
    lens = []
    n = 0
    while True:
        h, args = spine(t)
        L = len(args)
        lens.append(L)
        nxt = hs(t)
        if nxt is None:
            return ('hnf', h, args, n)
        # criterion: spine has stayed >= need+3+MARGIN for the last half of the run and n >= 60
        if n >= 60 and min(lens[n//2:]) >= need + 3 + MARGIN:
            return ('spine', args[::-1][:need], n)
        if n >= FUEL or size(t) > CAP:
            stats['unsure'] += 1
            return ('unknown', None, n)
        t = nxt; n += 1
def inf(t, d, hs):
    if d == 0: return '.'
    key = (t, d)
    if key in memo: return memo[key]
    stats['heads'] += 1
    r = headinfo(t, hs, d)
    stats['maxsteps'] = max(stats['maxsteps'], r[-1])
    if r[0] == 'hnf':
        _, h, args, _ = r
        # tree: h a1 ... ak, a_k at depth 1, a_{k-1} at depth 2 ...
        def build(i, dd):   # term h a1..ai at depth dd
            if dd >= d: return '.'
            if i == 0: return h
            return (build(i - 1, dd + 1), inf(args[i - 1], d - dd - 1, hs))
        out = build(len(args), 0)
    elif r[0] == 'spine':
        items = r[1]
        def buildsp(k, dd):  # spine node whose right child is item k (1-based)
            if dd >= d: return '.'
            return (buildsp(k + 1, dd + 1), inf(items[k - 1], d - dd - 1, hs))
        out = buildsp(1, 0)
    else:
        out = '?'
    memo[key] = out
    return out
def tshow(x):
    if isinstance(x, str): return x
    a = tshow(x[1])
    if not isinstance(x[1], str): a = '(' + a + ')'
    return tshow(x[0]) + ' ' + a
def hasY(x):
    if x == 'Y': return True
    if isinstance(x, str): return False
    return hasY(x[0]) or hasY(x[1])
def cnt(x, c):
    if isinstance(x, str): return int(x == c)
    return cnt(x[0], c) + cnt(x[1], c)
D = int(sys.argv[1])
i1 = inf(T1, D, head_step); s1 = dict(stats)
memo.clear()
i2 = inf(T2, D, head_step); s2 = dict(stats)
memo.clear()
iy = inf(CY, D, head_stepD)
print('depth', D)
print('INF(t1) prefix ==  INF(t2) prefix:', i1 == i2, ' unknown nodes t1/t2:', cnt(i1,'?'), cnt(i2,'?'))
print('INF_delta(C[Y]) prefix == INF(t1) prefix:', iy == i1, ' Y in INF_delta prefix:', hasY(iy))
print('stats', stats)
print('INF(t1) prefix:', tshow(i1)[:3000])
