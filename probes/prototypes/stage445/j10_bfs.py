# (B) breadth-first search over the WHOLE peel tree (every carrying permanent item, up to IMAX per node; every carrying
# hnf argument; every head-divergent branch), not just the canonical path.  A node with no LIVE copy (all unapplied
# copies latent: 1st/2nd argument of an S-redex) is a dead leaf: no peel path below it can expose Y.
import sys, json, time, resource
from collections import deque
from j10_lib import *
from j10_live import counts

IMAX, NODES_MAX, LEVELS, SETTLE_RUNS = 4, 120, 40, 40


def items(res, imax=IMAX):
    Ls = res['Ls']; n = len(Ls)
    SM = [1 << 60] * (n + 1)
    for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
    out = []
    for kc, i, node in res['created']:
        if SM[kc + 1] >= i + 4 and kc <= n // 2:
            out.append(node)
            if len(out) >= imax: break
    return out


def settle_all(st, u, yreal, ctx, deeper, depth=0):
    """True if some carrying peel path from u reaches Y as a direct argument (hnf-exposure); collects deeper nodes"""
    if u == Y: return True
    if not st.UA[u] or counts(st, u)[1] == 0: ctx['latent'] += st.UA[u]; return False
    ctx['runs'] += 1
    if ctx['runs'] > SETTLE_RUNS: ctx['budget'] = True; return False
    res = run(st, u, yreal)
    if res['stop'] == 'cap':
        if not absorbed(res): deeper.append(u)
        return False
    if res['stop'] == 'Ybare': return True
    for a in reversed(res['stk']):
        if st.UA[a] and settle_all(st, a, yreal, ctx, deeper, depth + 1): return True
    return False


def bfs(t, pos):
    st = Store(200_000)
    with D._deep():
        term = st.parse(t); sub = at(st, term, pos); root = replace_at(st, term, pos, Y)
        q = deque([(root, 1)]); seen = {root}; explored = 0; maxlev = 1; latent_leaves = 0; settle_budget = 0
        try:
            while q:
                u, lev = q.popleft(); explored += 1; maxlev = max(maxlev, lev)
                if explored > NODES_MAX: return dict(outcome='budget', why='nodes_explored', maxlev=maxlev, explored=explored)
                if counts(st, u)[1] == 0: latent_leaves += 1; continue
                res = run(st, u, sub)
                if absorbed(res): continue
                for c in items(res):
                    ctx = dict(runs=0, latent=0, budget=False); deeper = []
                    if settle_all(st, c, sub, ctx, deeper):
                        return dict(outcome='nf', level=lev, explored=explored, maxlev=maxlev)
                    settle_budget += ctx['budget']
                    for d in deeper:
                        if d not in seen and lev < LEVELS:
                            seen.add(d); q.append((d, lev + 1))
            return dict(outcome='exhausted', maxlev=maxlev, explored=explored, latent_leaves=latent_leaves,
                        settle_budget=settle_budget)
        except Budget:
            return dict(outcome='budget', why='store', maxlev=maxlev, explored=explored)


def main():
    lst, start, count, outf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    T = terms_all()
    rows = [l.rstrip('\n').split('\t') for l in open(lst)][start:start + count]
    t0 = time.time()
    with open(outf, 'a') as fh:
        for row in rows:
            s, tid, path = row[:3]
            t1 = time.time()
            r = bfs(T[tid], path); r.update(set=s, tid=tid, path=path, tag=row[3] if len(row) > 3 else '',
                                          sec=round(time.time() - t1, 2))
            fh.write(json.dumps(r) + '\n'); fh.flush()
    print('done', start, count, 'time %.1f' % (time.time() - t0),
          'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))


if __name__ == '__main__':
    main()
