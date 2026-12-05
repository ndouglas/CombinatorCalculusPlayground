# level/width INF prefixes: each node = hnf (head + all args) or spine (first W bottom items), recursion to LEVEL
import sys
import inf as I
from sk2 import *
W = int(sys.argv[2]); LV = int(sys.argv[3])
memo = {}
def nf(t, lv, hs):
    if lv == 0: return '.'
    k = (t, lv)
    if k in memo: return memo[k]
    r = I.headinfo(t, hs, W)
    if r[0] == 'hnf': out = ('H', r[1], tuple(nf(a, lv - 1, hs) for a in r[2]))
    elif r[0] == 'spine': out = ('INF', tuple(nf(a, lv - 1, hs) for a in r[1]))
    else: out = '?'
    memo[k] = out; return out
def walk(x, f):
    f(x)
    if isinstance(x, tuple):
        for c in x[-1]: walk(c, f)
cnts = {}
def counter(name):
    def f(x):
        key = (name, x if isinstance(x, str) else x[0] + ('' if x[0]=='INF' else ':' + x[1]))
        cnts[key] = cnts.get(key, 0) + 1
    return f
a = nf(T1, LV, head_step); memo.clear()
b = nf(T2, LV, head_step); memo.clear()
c = nf(CY, LV, head_stepD)
walk(a, counter('t1')); walk(b, counter('t2')); walk(c, counter('CY'))
print('W', W, 'LV', LV, 't1==t2', a == b, 'CY==t1', c == a, 'unknown:', [v for k, v in cnts.items() if k[1] == '?'])
print(sorted(cnts.items()))
