# random peel walks on #6321 LR recording the abstract shape (M_k -> M) of every live node, and of every node at depth >= 10
import sys, re, random
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
nw, depth, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); shapes = Counter(); deep = Counter(); kinds = Counter()
for b in range(nw // 10):
    st = Store(1_500_000)
    with D._deep():
        term = st.parse(T6321); sub = at(st, term, 'LR'); root = replace_at(st, term, 'LR', Y); A = Abbr(st, K=60)
        for _ in range(10):
            u = root
            for d in range(depth):
                if u == Y or not st.UA[u]: break
                s = re.sub(r'M\d+', 'M', A.show(u, 200))
                if counts(st, u)[1] == 0: kinds['latent'] += 1; break
                shapes[s] += 1
                if d >= 10: deep[s] += 1
                res = run(st, u, sub)
                if res['stop'] == 'cap':
                    if absorbed(res): break
                    kids = KT.items(res, 8)
                elif res['stop'] == 'hnf':
                    kids = [a for a in reversed(res['stk']) if st.UA[a]]
                else: kinds[res['stop']] += 1; break
                if not kids: break
                u = rng.choice(kids)
    del st
print('distinct live shapes', len(shapes), 'at depth>=10:', len(deep), kinds)
for s, c in deep.most_common(40): print('%6d %s' % (c, s))
print('--- live shapes containing S-world (no M) at depth >= 10:', sum(c for s, c in deep.items() if 'M' not in s))
