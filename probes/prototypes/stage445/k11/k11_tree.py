# k11_tree: breadth-first search over the WHOLE peel tree of a marked term (all carrying permanent items of a
# head-divergent node, up to IMAX; all carrying hnf arguments), with the latent prune (0 live copies -> certified
# leaf) and absorption (no carrying entry left in the run -> certified).  Exposure = a node that is Y, or an hnf
# with Y as a direct argument (E1 / E2), or a Ybare run.  Records an abstract shape (M_k -> M) of every node.
import sys, re, json, time, resource
from collections import deque, Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *

def items(res, imax):
    Ls = res['Ls']; n = len(Ls)
    SM = [1 << 60] * (n + 1)
    for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
    out = []
    for kc, i, node in res['created']:
        if SM[kc + 1] >= i + 4 and kc <= n // 2:
            out.append(node)
            if len(out) >= imax: break
    return out

def explore(t, pos, depth_max, nodes_max, imax=12, store=1_500_000, plant=None, verbose=False, abbr=True):
    st = Store(store)
    stats = Counter(); shapes = Counter(); exposures = []
    with D._deep():
        term = st.parse(t); sub = at(st, term, pos)
        if plant is not None: sub = st.parse(plant); term = replace_at(st, term, pos, sub)
        root = replace_at(st, term, pos, Y)
        A = Abbr(st) if abbr else None
        q = deque([(root, 0, '')]); seen = {root}; maxd = 0
        try:
            while q:
                u, d, path = q.popleft(); maxd = max(maxd, d); stats['nodes'] += 1
                if stats['nodes'] > nodes_max: stats['stop_nodes'] = 1; break
                if A is not None:
                    shapes[re.sub(r'M\d+', 'M', A.show(u, 120))] += 1
                if u == Y: exposures.append((d, path, 'E0')); continue
                if not st.UA[u]: stats['nocarry'] += 1; continue
                if counts(st, u)[1] == 0: stats['latent_leaf'] += 1; continue
                res = run(st, u, sub)
                if res['stop'] == 'Ybare': exposures.append((d, path, 'E0run')); continue
                if res['stop'] == 'cap':
                    if absorbed(res): stats['absorbed'] += 1; continue
                    its = items(res, imax); stats['div'] += 1
                    if not its: stats['div_noitem'] += 1
                    kids = [(c, 'I%d' % j) for j, c in enumerate(its)]
                elif res['stop'] == 'hnf':
                    stats['hnf'] += 1
                    args = list(reversed(res['stk']))
                    hit = [j for j, a in enumerate(args) if a == Y]
                    if hit: exposures.append((d, path, 'E%d' % (hit[0] + 1), A.show(u, 200) if A else '')); continue
                    kids = [(a, 'H%d' % j) for j, a in enumerate(args) if st.UA[a]]
                else:
                    stats['other_' + res['stop']] += 1; continue
                if d < depth_max:
                    for c, lab in kids:
                        if c not in seen: seen.add(c); q.append((c, d + 1, path + lab))
                else: stats['frontier'] += len(kids)
        except Budget: stats['stop_store'] = 1
        stats['queue_left'] = len(q); stats['maxdepth'] = maxd; stats['store'] = len(st.L)
    return dict(stats=dict(stats), exposures=exposures[:20], n_exp=len(exposures)), shapes

if __name__ == '__main__':
    t, pos, dm, nm = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    plant = sys.argv[5] if len(sys.argv) > 5 and sys.argv[5] != '-' else None
    t0 = time.time()
    r, sh = explore(t, pos, dm, nm, plant=plant)
    print(json.dumps(r))
    print('distinct shapes', len(sh))
    for s, c in sh.most_common(60): print('%5d  %s' % (c, s))
    print('time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
