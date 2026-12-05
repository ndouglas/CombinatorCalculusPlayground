# INF tree of C[Y] (delta world), one head run per item-node; spine nodes derived from the same run.
import sys, re
from collections import Counter, defaultdict
from tk import *
H = int(sys.argv[1]); DEPTH = int(sys.argv[2]); BUDGET = int(sys.argv[3])
AB = Abbr()
def run(D):
    t = D; terms = [t]; ns = []; kinds = []
    for k in range(H):
        h, args = spine(t)
        if h == 'Y' and not args: return ('fail',)
        if h == 'S' and len(args) <= 2: return ('hnf', args, k)
        ns.append(len(args)); kinds.append(h)
        t = head_step(t); terms.append(t)
        if size(t) > 200000: return ('cap',)
    return ('div', terms, ns, kinds)
def splits(r, j):
    """earliest step s at which bottom-j arg is permanent (and all bottom<j too)"""
    _, terms, ns, kinds = r
    s = len(ns)
    while s > 0 and ns[s-1] >= j + (3 if kinds[s-1] == 'S' else 1): s -= 1
    return s
def strip(t, j):
    args = []
    for _ in range(j): args.append(t[1]); t = t[0]
    return t, args[::-1]
def norm(s):
    ks = [int(x) for x in re.findall(r'Q(\d+)', s)]
    if not ks: return s
    m = min(ks)
    return re.sub(r'Q(\d+)', lambda mo: 'Q[%+d]' % (int(mo.group(1)) - m) if int(mo.group(1)) != m else 'Q[m]', s)
runs = {}
# node = ('item', D) or ('sp', D, j): spine node j of item-node D (j>=1): term t_{s_j} minus bottom j args
count = 0; shapes = Counter(); bad = Counter(); depthof = {}
from collections import deque
q = deque([(('item', parse(CYs)), 0)])
seen = set(); lines = []
while q and count < BUDGET:
    nd, d = q.popleft()
    key = nd
    if key in seen: continue
    seen.add(key); count += 1
    if nd[0] == 'item':
        D = nd[1]
        if unapplied(D) == 0: shapes[('J', '-')] += 1; continue
        if D not in runs: runs[D] = run(D)
        r = runs[D]
        if r[0] == 'hnf':
            shapes[('hnf', norm(AB.show(D, 150)))] += 1
            kids = [('item', a) for a in r[1]]
        elif r[0] == 'div':
            if r[2][-1] < 25: bad['short'] += 1; continue
            kids = [('sp', D, 1)]
            shapes[('div', norm(AB.show(D, 150)))] += 1
        else:
            bad[r[0]] += 1; continue
    else:
        _, D, j = nd
        r = runs[D]
        s = splits(r, j)
        if s > H // 2: bad['late'] += 1; continue
        E, args = strip(r[1][s], j)
        c = args[0]          # the bottom-j arg is args[0] (first of the stripped j)
        # node is E' = t_s minus bottom (j-1) args = app E c ; children: spine node j+1 and item c
        kids = [('sp', D, j + 1), ('item', c)]
        if unapplied(c) and unapplied(E) == 0: pass
    if d < DEPTH:
        for k in kids: q.append((k, d + 1))
print('nodes', count, 'bad', dict(bad), 'runs', len(runs))
for (tag, sh), c in sorted(shapes.items(), key=lambda x: (-x[1], x[0])): print(c, tag, sh)
