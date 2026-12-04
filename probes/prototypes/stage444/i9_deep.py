# i9 deep: the full C32(b) peel search with residual semantics (general form, no twin rule).
# node u (a term over S, v-atoms, Y = unconsumed residuals of the marked occurrence):
#   u == Y                -> EXPOSED (E0 at this node; E1/E2 are one hnf-peel above it)
#   no unapplied Y in u    -> dead (all residuals applied)
#   head run (N steps): hnf -> children = hnf arguments (H); divergent -> children = permanent items holding an
#   unapplied Y, created in the first half of the window (L); v-head -> stuck.
# usage: python3 i9_deep.py SRC START COUNT POSCAP OUT
import sys, json, time, resource
sys.setrecursionlimit(100000)
from i9_lib import Store, positions, replace_at, run, Y, S
import i9_drive_load as LD
src, start, count, poscap, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
NODE_N, MAXD, BUDGET, KIDS = 1000, 12, 300, 12

def children(st, u, cache):
    r = cache.get(u)
    if r is not None: return r
    res = run(st, u, YREAL[0], NODE_N)
    if res['stop'] == 'hnf':
        stk = res['stk_final']; h = res['h_final']
        kids = [('H', i, x) for i, x in enumerate(reversed(stk)) if st.UA[x]]
        r = ('H', kids)
    elif res['stop'] != 'cap':
        r = (res['stop'], [])
    else:
        Ls = res['Ls']; n = len(Ls); INF = 1 << 60
        SM = [INF] * (n + 1)
        for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
        kids = []
        for (kc, i, ch, node) in res['created']:
            if kc <= n // 2 and (SM[kc + 1] if kc + 1 <= n else INF) >= i + 4:
                kids.append(('L', i, node))
        kids.sort(key=lambda c: c[1])   # bottom-most item first = shallowest INF items
        r = ('L', kids[:KIDS])
    cache[u] = r
    return r

def search(st, t):
    """BFS over distinct nodes (hash-consed), shallowest exposure; budget on distinct expansions"""
    from collections import deque
    cache = {}; seen = {t}; q = deque([(t, 0, '')]); n = 0; cut = False
    while q:
        u, d, p = q.popleft()
        if u == Y: return ('exposed', d, p, n)
        if not st.UA[u]: continue
        if d >= MAXD: cut = True; continue
        n += 1
        if n > BUDGET: return ('budget', None, None, n)
        kind, kids = children(st, u, cache)
        if kind not in ('H', 'L'): cut = True
        for (k, i, c) in kids:
            if c not in seen:
                seen.add(c); q.append((c, d + 1, p + ('.' if p else '') + '%s%d' % (k, i)))
    return ('cut' if cut else 'dead', None, None, n)

YREAL = [None]
STRIDE = int(sys.argv[6]) if len(sys.argv) > 6 else 1
terms = LD.load(src)[start:start + count:STRIDE]
t0 = time.time()
with open(out, 'a') as f:
    for tid, s in terms:
        st = Store(); t = st.parse(s)
        ps = positions(st, t)
        if len(ps) > poscap:
            step = len(ps) / poscap; ps = [ps[int(i * step)] for i in range(poscap)]
        for path, sub, depth in ps:
            m = replace_at(st, t, path, Y); YREAL[0] = sub
            r = search(st, m)
            f.write(json.dumps(dict(src=src, tid=tid, path=path, ystr=st.show(sub, 60), res=r)) + '\n')
print('done', src, start, count, 'time %.1f s' % (time.time() - t0), 'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
