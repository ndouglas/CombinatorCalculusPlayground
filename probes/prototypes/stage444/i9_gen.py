# 2000 random head-divergent S-terms with 12..14 leaves (Remy-uniform shapes), divergence = no hnf in 3000 head steps
import random, sys, resource
from i9_lib import Store, run, S
random.seed(9)
def remy(n):
    # uniform random full binary tree with n leaves (Remy); returns nested tuples
    # nodes: list of [left,right] or None for leaf
    kids = {0: None}; parent = {0: None}; cnt = 1
    for _ in range(n - 1):
        v = random.randrange(cnt)          # existing node
        new_int, new_leaf = cnt, cnt + 1; cnt += 2
        p = parent[v]
        pair = [v, new_leaf] if random.random() < 0.5 else [new_leaf, v]
        kids[new_int] = pair; kids[new_leaf] = None
        parent[new_int] = p; parent[v] = new_int; parent[new_leaf] = new_int
        if p is not None:
            kp = kids[p]; kp[kp.index(v)] = new_int
    root = [k for k, p in parent.items() if p is None][0]
    def show(u, paren):
        if kids[u] is None: return 'S'
        s = show(kids[u][0], False) + ' ' + show(kids[u][1], True)
        return '(' + s + ')' if paren else s
    return show(root, False)
out = []; seen = set(); tried = 0
while len(out) < 2000:
    n = random.choice([12, 13, 14]); s = remy(n); tried += 1
    if s in seen: continue
    seen.add(s)
    st = Store(); t = st.parse(s)
    r = run(st, t, S, 3000)
    if r['stop'] == 'cap': out.append((n, s))
with open('i9_rnd14.tsv', 'w') as f:
    for i, (n, s) in enumerate(out): f.write('r%d\t%s\t%d\n' % (i, s, n))
print('tried', tried, 'kept', len(out), 'peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)
