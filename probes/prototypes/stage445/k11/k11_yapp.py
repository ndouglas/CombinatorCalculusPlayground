# does the planted Y ever reach the head (get applied) in head runs of peel nodes?  sub = v0 (inert atom): a run that
# applies Y stops with 'vhead'.  Random walks; counts stops.
import sys, random
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
t, pos, nw, depth = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(1); stops = Counter(); firstv = Counter()
for b in range(nw // 10):
    st = Store(1_500_000)
    with D._deep():
        term = st.parse(t); sub = at(st, term, pos); root = replace_at(st, term, pos, Y)
        for _ in range(10):
            u = root
            for d in range(depth):
                if not st.UA[u] or u == Y: break
                rv = run(st, u, D.V0); stops[rv['stop']] += 1
                if rv['stop'] == 'vhead': firstv[d] += 1
                res = run(st, u, sub)
                if res['stop'] == 'cap':
                    if absorbed(res): break
                    kids = KT.items(res, 8)
                elif res['stop'] == 'hnf': kids = [a for a in reversed(res['stk']) if st.UA[a]]
                else: break
                if not kids: break
                u = rng.choice(kids)
    del st
print('runs with Y inert (v0):', dict(stops), 'vhead by depth', dict(sorted(firstv.items())))
