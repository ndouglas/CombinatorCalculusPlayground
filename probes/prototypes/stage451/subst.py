from base import *
from cmp import cmp, diffs, seen
import cmp as C
W1, W2, W3 = parse('S S (S S) S'), parse('S S S S S'), parse('S S (S S S)')
memo = {}
def sub(t):
    if t in memo: return memo[t]
    if t in (W1, W2): r = W3
    elif t == 0: r = 0
    else: r = app(sub(fun(t)), sub(arg(t)))
    memo[t] = r; return r
P = [l.strip().split(' | ') for l in open('pairs17.txt')]
for i, (s1, s2) in enumerate(P):
    seen.clear(); diffs.clear()
    cmp(parse(s1), parse(s2), (), 30)
    ok = [sub(d[3]) == sub(d[4]) for d in diffs]
    print(i, len(diffs), ok)
