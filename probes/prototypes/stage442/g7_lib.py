# g7 part B core: compare C[y1] vs C[y2] (real twins) and analyse C[Y] (Y an inert atom).
import g7_hc as H
from g7_hc import Y
TWINS = {
 'P1': ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),
 'P2': ('S (S (S S) S) (S (S S) S)', 'S (S S (S (S S) S)) (S (S S (S S)) S)'),
 'P3': ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))'),
 'P4': ('S (S (S (S S)) S) (S (S S) S)', 'S (S (S S (S S)) S) (S (S (S S S)) S)'),
}
def install(pair):
    """set the derived rule Y x -> N[x] for twin pair; call before H.freeze()"""
    a, b = TWINS[pair]
    na = H.nf(H.app(H.parse(a), H.V0)); nb = H.nf(H.app(H.parse(b), H.V0))
    assert na is not None and na == nb
    H.YRULE[0] = na
    return a, b
def ua(t): return H.unapplied(t, Y, {})
def prefix_free(args):
    """largest p such that the operator S a1..ap holds no unapplied Y (args from p on must be certified)"""
    memo = {}
    for i, a in enumerate(args):
        if H.unapplied(a, Y, memo): return i
    return len(args)
def cert(t, d=6, K=400):
    """sound convertibility certificate for t[y1] ~ t[y2]: a reduct splits as P a_{p+1}..a_n with P free of unapplied Y
    and each a_i certified (congruence + y1 v ->* N <-* y2 v).  True = proved, None = not found"""
    if not ua(t): return True
    if d == 0: return None
    n = H.nf(t)
    if n is not None: return True if not ua(n) else None
    h = H.hnf(t)
    if h is not None:
        if H.head(h) == Y: pass
        for a in H.spine(h):
            if cert(a, d - 1, K) is not True: return None
        return True
    for u in H.head_items(t, K)[::max(1, K // 40)]:
        args = H.spine(u); p = prefix_free(args)
        if p is None: continue
        if all(cert(a, d - 1, max(K // 2, 100)) is True for a in args[p:]): return True
    return None
def local_shape(n):
    """the smallest subterm of n having Y as a direct argument, with Y shown as □"""
    best = [None]
    seen = set()
    def go(t):
        if t < H.NATOMS or t in seen or best[0] is not None: return
        seen.add(t)
        args = H.spine(t)
        if any(a == Y for a in args):
            best[0] = t; return
        for a in args: go(a)
    go(n)
    if best[0] is None: return '?'
    s = best[0]; hd = H.head(s); args = H.spine(s)
    parts = [H.ANAME[hd]] + ['□' if a == Y else (H.show(a, 30) if H.LV[a] <= 6 else 'a%d' % H.LV[a]) for a in args]
    return ' '.join(p if (' ' not in p or p.startswith('a')) else '(' + p + ')' for p in parts)
def sym_expose(t, budget=3000):
    """BFS on the symbolic INF of C[Y]; first finite position holding an unapplied Y outside Y-headed hnfs.
    returns (path, node kind, local shape) or ('none', reason)"""
    from collections import deque
    q = deque([(t, ())]); n = 0; yhead = 0
    while q and n < budget:
        x, p = q.popleft(); n += 1
        if not ua(x): continue
        if x == Y: return ('expose', p, 'bare', '□')
        nx = H.nf(x)
        if nx is not None:
            return ('expose', p, 'N', local_shape(nx))
        h = H.hnf(x)
        if h is not None:
            if H.head(h) == Y: yhead += 1; continue
            q.extend((a, p + (('H', i),)) for i, a in enumerate(H.spine(h)))
            continue
        items = H.permanent_items(x, H.LZ_HORIZON)[:H.LZ_ITEMS]
        q.extend((a, p + (('L', i),)) for i, a in enumerate(items))
    return ('none', n, yhead)
def pathstr(p): return '.'.join('%s%d' % (k, i) for k, i in p) or 'root'
def analyse(sym, y1, y2, B1=10_000, B2=100_000, nohnf_K=600):
    """sym: C[Y].  Returns a dict."""
    r = {}
    a = H.subst(sym, Y, y1); b = H.subst(sym, Y, y2)
    if len(H.head_items(a, nohnf_K)) <= nohnf_K: r['cls'] = 'hnf-or-nf'; return r
    if len(H.head_items(b, nohnf_K)) <= nohnf_K: r['cls'] = 'MISMATCH'; return r
    r['ua'] = ua(sym)
    v, nodes, info = H.lazy_compare(a, b, B1)
    r['lazy1'] = (v, nodes)
    if v == 'differs':
        p, x, y, kx, ky = info
        r['diffpath'] = pathstr(p); r['diffkind'] = (kx[0], ky[0])
        r['cls'] = 'differs'
        try: r['expose'] = sym_expose(sym)
        except H.BudgetExceeded: r['expose'] = ('budget',)
        if r['expose'][0] == 'expose': r['expose'] = ('expose', pathstr(r['expose'][1]), r['expose'][2], r['expose'][3])
        return r
    # agree at B1
    c = cert(sym)
    r['cert'] = c
    if c is True: r['cls'] = 'agree-certified'; return r
    v2, nodes2, info2 = H.lazy_compare(a, b, B2)
    r['lazy2'] = (v2, nodes2)
    if v2 == 'differs':
        r['cls'] = 'differs-deep'; r['diffpath'] = pathstr(info2[0])
        try: e = sym_expose(sym, 20000)
        except H.BudgetExceeded: e = ('budget',)
        r['expose'] = ('expose', pathstr(e[1]), e[2], e[3]) if e[0] == 'expose' else e
        return r
    cv = H.conv(a, b, 200, 8)
    r['conv'] = cv
    r['cls'] = 'agree-joined' if cv else ('agree-REFUTED' if cv is False else 'AGREE-OPEN')
    try: r['expose'] = sym_expose(sym, 20000)
    except H.BudgetExceeded: r['expose'] = ('budget',)
    if r['expose'][0] == 'expose': r['expose'] = ('expose', pathstr(r['expose'][1]), r['expose'][2], r['expose'][3])
    return r
# ---------------- directed exposure search (symbolic, Y-rule installed) ----------------
EXP_H, EXP_ITEMS = 300, 30
def sym_children(x):
    """('N', nf) | ('H', args) | ('L', items, engine_has_Y)"""
    n = H.nf(x)
    if n is not None: return ('N', n)
    h = H.hnf(x)
    if h is not None: return ('H', H.spine(h))
    us = H.head_items(x, EXP_H)
    items = H.permanent_items(x, EXP_H)[:EXP_ITEMS]
    return ('L', items)
def expose_search(t, maxdepth=14, budget=4000):
    """iterative-deepening DFS for the shallowest finite INF position of C[Y] holding an unapplied Y.
    returns dict(found, path, depth, shape, nodes, held) — held counts L nodes whose first EXP_ITEMS items carry no
    unapplied Y although the node does (the copy is still inside the engine part at the window's end)"""
    cache = {}
    stats = {'nodes': 0, 'held': 0}
    def kids(x):
        r = cache.get(x)
        if r is None:
            stats['nodes'] += 1
            if stats['nodes'] > budget: raise StopIteration
            r = sym_children(x); cache[x] = r
            if r[0] == 'L' and not any(ua(c) for c in r[1]): stats['held'] += 1
        return r
    def dfs(x, path, d):
        if not ua(x): return None
        if x == Y: return (path, 'bare', '□')
        k = kids(x)
        if k[0] == 'N':
            return (path, 'N', local_shape(k[1])) if ua(k[1]) else None
        if d == 0: return None
        for i, c in enumerate(k[1]):
            r = dfs(c, path + ((k[0], i),), d - 1)
            if r: return r
        return None
    try:
        for D in list(range(0, 5)) + [maxdepth]:      # shallowest up to depth 4, then a plain depth-limited DFS
            r = dfs(t, (), D)
            if r: return {'found': True, 'path': pathstr(r[0]), 'depth': len(r[0]), 'kind': r[1], 'shape': r[2],
                          'nodes': stats['nodes'], 'held': stats['held'], 'shallowest': D <= 4}
    except StopIteration: return {'found': False, 'why': 'budget', 'nodes': stats['nodes'], 'held': stats['held']}
    return {'found': False, 'why': 'depth', 'nodes': stats['nodes'], 'held': stats['held']}
def real_follow(a, b, path):
    """walk `path` in the real terms with the lazy-compare node(); verdict at the end"""
    if path != 'root':
        for step in path.split('.'):
            k, i = step[0], int(step[1:])
            ka, ca = H.node(a); kb, cb = H.node(b)
            if ka[0] != kb[0]: return ('kind-differs-early', ka[0], kb[0])
            if k == 'L':
                # the real windows are LZ_HORIZON / LZ_ITEMS; use the symbolic extraction sizes instead
                ca = H.permanent_items(a, EXP_H)[:EXP_ITEMS]; cb = H.permanent_items(b, EXP_H)[:EXP_ITEMS]
            if i >= len(ca) or i >= len(cb): return ('path-missing', len(ca), len(cb))
            a, b = ca[i], cb[i]
    na, nb = H.nf(a), H.nf(b)
    if na is not None and nb is not None: return ('verified-differ',) if na != nb else ('same-nf',)
    return ('end-not-nf', na is None, nb is None)
import signal, time as _time
class Timeout(Exception): pass
def _alarm(sig, frm): raise Timeout()
signal.signal(signal.SIGALRM, _alarm)
def timed(sec, f, *a):
    signal.alarm(sec)
    t = _time.time()
    try: return f(*a), round(_time.time() - t, 1)
    except Timeout: return 'TIMEOUT', sec
    finally: signal.alarm(0)
def analyse2(sym, y1, y2, lazyB=1000, deepB=0, nohnf_K=600, T=(60, 40, 15, 60)):
    r = {}
    if len(H.head_items(sym, nohnf_K)) <= nohnf_K:
        r['cls'] = 'hnf-or-nf'; return r
    if not ua(sym):
        r['cls'] = 'no-unapplied-twin'; return r
    e, r['t_exp'] = timed(T[0], expose_search, sym)
    if e == 'TIMEOUT': e = {'found': False, 'why': 'timeout'}
    r['exp'] = e
    a = H.subst(sym, Y, y1); b = H.subst(sym, Y, y2)
    if e['found']:
        r['real'], r['t_real'] = timed(T[1], real_follow, a, b, e['path'])
        r['cls'] = 'exposed'
    else:
        c, r['t_cert'] = timed(T[1], cert, sym)
        r['cert'] = c
        if c is True: r['cls'] = 'certified-convertible'; return r
        r['cls'] = 'NOT-EXPOSED'
    if lazyB:
        lz, r['t_lazy'] = timed(T[2], H.lazy_compare, a, b, lazyB)
        r['lazy'] = 'TIMEOUT' if lz == 'TIMEOUT' else (lz[0], lz[1], pathstr(lz[2][0]) if lz[2] else None)
    if r['cls'] == 'NOT-EXPOSED' and deepB:
        lz, r['t_deep'] = timed(T[3], H.lazy_compare, a, b, deepB)
        r['lazy_deep'] = 'TIMEOUT' if lz == 'TIMEOUT' else (lz[0], lz[1], pathstr(lz[2][0]) if lz[2] else None)
        if lz != 'TIMEOUT' and lz[0] == 'agree':
            cv, _ = timed(T[3], H.conv, a, b, 200, 8); r['conv'] = cv
    return r
