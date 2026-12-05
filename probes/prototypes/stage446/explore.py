# empirical INF-node explorer on the marked term C[Y] (delta: Y a -> twinN a)
import sys, re
from collections import Counter, deque
from tk import *
H = int(sys.argv[1]); DEPTH = int(sys.argv[2]); BUDGET = int(sys.argv[3])
AB = Abbr()
def run(D):
    t = D; terms = [t]; ns = []; kinds = []
    for k in range(H):
        h, args = spine(t)
        if h == 'Y' and not args: return ('fail', None)
        if h == 'S' and len(args) <= 2: return ('hnf', args, k)
        nxt = head_step(t)
        ns.append(len(args)); kinds.append(h)
        t = nxt; terms.append(t)
        if size(t) > 200000: return ('cap', None)
    # earliest s with bottom permanent from s on
    s = len(ns)
    while s > 0 and ns[s-1] >= (4 if kinds[s-1] == 'S' else 2): s -= 1
    if s > H // 2 or ns[-1] < 20: return ('unsure', ns[-1], s)
    # also check the length of the left part E_s stays >= 3 is implied
    return ('split', terms[s], s)
memo = {}
def node(D):
    if D in memo: return memo[D]
    if unapplied(D) == 0: r = ('J',)
    else: r = run(D)
    memo[D] = r; return r
root = parse(CYs)
q = deque([(root, 0, 'r')]); shapes = Counter(); n = 0; bad = Counter(); seen = set()
while q and n < BUDGET:
    D, d, path = q.popleft()
    if D in seen: continue
    seen.add(D); n += 1
    r = node(D)
    s = AB.show(D, 200)
    sh = re.sub(r'Q\d+', 'Q', s)
    tag = r[0]
    shapes[(tag, sh if len(sh) < 120 else sh[:120])] += 1
    if d < 6: print(d, path, tag, s, r[2] if tag in ('hnf','split') else '')
    if tag == 'hnf': kids = r[1]
    elif tag == 'split': kids = [r[1][0], r[1][1]]
    else:
        if tag != 'J': bad[tag] += 1
        continue
    if d < DEPTH:
        for i, k in enumerate(kids): q.append((k, d+1, path + str(i)))
print('nodes', n, 'bad', dict(bad))
for (tag, sh), c in sorted(shapes.items(), key=lambda x: -x[1])[:80]: print(c, tag, sh)
