# Stage 416: hash-consed S-terms (integer ids) so that head sequences of 100+ steps, whose items are huge as trees but
# small as DAGs, can be inspected cheaply. S = 0; app(a, b) is interned. Provides head_step, lo_step with caps (nf),
# hnf, head_items, permanent_items, INF keys — the stage413 vocabulary — plus the periodic-stream analysis.
import sys, time
from poolguard import Pool
sys.setrecursionlimit(1000000)
S = 0
L = [None]; R = [None]; LV = [1]; APP = {}; APPD = {}; BASE = [0]
import os
NODE_BUDGET = int(os.environ.get('HC_NODE_BUDGET', 20_000_000))   # per-task scratch nodes; a runaway term raises BudgetExceeded
class BudgetExceeded(Exception): pass
def app(a, b):
    k = (a, b); i = APP.get(k)
    if i is None:
        i = APPD.get(k)
        if i is None:
            i = len(L)
            if BASE[0] and i - BASE[0] > NODE_BUDGET: raise BudgetExceeded(f"{i - BASE[0]} scratch nodes")
            (APPD if BASE[0] else APP)[k] = i; L.append(a); R.append(b); LV.append(LV[a] + LV[b])
    return i
def freeze():
    """everything interned so far is permanent (the enumerated terms); later ids are per-task scratch"""
    BASE[0] = len(L)
def reset():
    """drop per-task scratch ids and all memo tables — keeps worker memory bounded across thousands of tasks"""
    n = BASE[0]
    if n == 0: return
    del L[n:]; del R[n:]; del LV[n:]; APPD.clear()
    for d in (_hs, _lo, _nf, _h): d.clear()
MEMO_LIMIT = 500_000  # cache entries per dict; clearing only costs recomputation, never changes results
def _memo(d, k, v):
    if len(d) >= MEMO_LIMIT: d.clear()
    d[k] = v; return v
def leaves(t): return LV[t]
def spine(t):
    args = []
    while t != S:
        args.append(R[t]); t = L[t]
    return args[::-1]
def unspine(args):
    t = S
    for a in args: t = app(t, a)
    return t
def of_tuple(t):
    return S if t == 0 else app(of_tuple(t[0]), of_tuple(t[1]))
def show(t):
    if t == S: return 'S'
    a, b = L[t], R[t]
    return show(a) + ' ' + (('(' + show(b) + ')') if b != S else 'S')
def terms(n):
    if n == 1: return [S]
    out = []
    for k in range(1, n):
        for a in terms(k):
            for b in terms(n - k):
                out.append(app(a, b))
    return out
_hs = {}
def head_step(t):
    if t in _hs: return _hs[t]
    a = spine(t)
    if len(a) < 3: r = None
    else:
        x, y, z = a[0], a[1], a[2]
        r = app(app(x, z), app(y, z))
        for w in a[3:]: r = app(r, w)
    return _memo(_hs, t, r)
_lo = {}
def lo_step(t):
    if t in _lo: return _lo[t]
    if t == S: r = None
    else:
        a = spine(t)
        if len(a) >= 3: r = head_step(t)
        else:
            r = None
            for i, x in enumerate(a):
                y = lo_step(x)
                if y is not None:
                    a2 = list(a); a2[i] = y; r = unspine(a2); break
    return _memo(_lo, t, r)
NF_STEPS, NF_SIZE, HCAP = 3000, 400, 300
_nf = {}
def nf(t):
    if t in _nf: return _nf[t]
    u = t
    for _ in range(NF_STEPS):
        v = lo_step(u)
        if v is None: return _memo(_nf, t, u)
        if LV[v] > NF_SIZE: return _memo(_nf, t, None)
        u = v
    return _memo(_nf, t, None)
_h = {}
def hnf(t):
    if t in _h: return _h[t]
    u = t
    for _ in range(HCAP):
        v = head_step(u)
        if v is None: return _memo(_h, t, u)
        u = v
    return _memo(_h, t, None)
def head_items(t, K):
    us = [t]; u = t
    for _ in range(K):
        u = head_step(u)
        if u is None: break
        us.append(u)
    return us
def permanent_items(t, K):
    us = head_items(t, K)
    if len(us) <= K: return []          # reached an hnf
    m = min(len(spine(u)) for u in us[K // 2:])
    st = spine(us[K // 2])
    q = max(m - 3, 0)
    return st[len(st) - q:][::-1]       # bottom first
ITEMS = 8
def INF(t, d, K=60):
    """INF approximant to depth d; no-hnf nodes expose at most ITEMS permanent items (a coarse key: equal keys are a
    necessary condition for equal INFs, never a certificate)"""
    if d == 0: return '*'
    n = nf(t)
    if n is not None: return ('N', n)
    h = hnf(t)
    if h is not None: return ('H',) + tuple(INF(a, d - 1, K) for a in spine(h))
    return ('L',) + tuple(INF(a, d - 1, K) for a in permanent_items(t, K)[:ITEMS])
# ---- periodic streams ----
K = 160; D = 3
def analyse(t):
    reset()
    items = permanent_items(t, K)
    keys = [INF(c, D) for c in items]
    n = len(keys)
    lit = [(i, j) for i in range(n) for j in range(i + 1, n) if items[i] == items[j]]
    infeq = [(i, j) for i in range(n) for j in range(i + 1, n) if keys[i] == keys[j]]
    per = None
    for p in range(1, n // 2 + 1):
        for s in range(0, n - 2 * p + 1):
            if all(keys[i] == keys[i + p] for i in range(s, n - p)):
                per = (s, p); break
        if per: break
    return (t, n, [LV[c] for c in items], lit, infeq, per)
def init(n):
    for k in range(1, n + 1): terms(k)
    freeze()
def classify(t):
    reset()
    if nf(t) is not None: return (t, 'wn')
    if hnf(t) is not None: return (t, 'hnf')
    return (t, 'nohnf')
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    if len(sys.argv) > 3: K = int(sys.argv[3])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    # ids are deterministic given the enumeration order, so each worker rebuilds the same tables in `init`
    with Pool(W, initializer=init, initargs=(N,)) as p:
        cls = p.map(classify, allt, chunksize=200)
        divs = [t for t, c in cls if c != 'wn']; nohnf = [t for t, c in cls if c == 'nohnf']
        print(f"<= {N}: {len(allt)} terms, divergent {len(divs)}, no-hnf {len(nohnf)} ({time.time()-t0:.0f}s)", flush=True)
        nitems = {}; anylit = anyinf = nper = 0; ex = []; exinf = []
        for t, n, sz, lit, infeq, per in p.imap_unordered(analyse, nohnf, chunksize=10):
            nitems[n] = nitems.get(n, 0) + 1
            if lit: anylit += 1
            if infeq:
                anyinf += 1
                if len(exinf) < 10: exinf.append((show(t), n, sz, lit, infeq))
            if per:
                nper += 1
                if len(ex) < 40: ex.append((show(t), n, sz, lit, infeq, per))
    print(f"items per term (count: terms): {sorted(nitems.items())}")
    print(f"terms with a literal repeat among their first items: {anylit}; with an INF_{D}-equal repeat: {anyinf}; eventually periodic (>= 2 periods seen): {nper} ({time.time()-t0:.0f}s)")
    for e in exinf: print("  INF-equal repeat:", e)
    for e in ex: print("  PERIODIC:", e)
# ---- certified convertibility (port of stage413_inf.conv): True = joinable (certificate), False = proved not, None = ?
def conv(t, u, fuel, depth=6):
    if t == u: return True
    nt, nu = nf(t), nf(u)
    if nt is not None and nu is not None: return nt == nu
    if (nt is None) != (nu is None): return False
    if depth == 0: return None
    ht, hu = hnf(t), hnf(u)
    if ht is not None and hu is not None:
        at, au = spine(ht), spine(hu)
        if len(at) != len(au): return False
        res = True
        for x, y in zip(at, au):
            r = conv(x, y, fuel, depth - 1)
            if r is False: return False
            if r is None: res = None
        return res
    if (ht is None) != (hu is None): return False
    ts = head_items(t, fuel); us = head_items(u, fuel)
    for k, tk in enumerate(ts):
        for l, ul in enumerate(us):
            a, b = spine(tk), spine(ul)
            if len(a) != len(b): continue
            ok = True
            for x, y in zip(a, b):
                r = conv(x, y, max(fuel // 2, 4), depth - 1)
                if r is not True: ok = False; break
            if ok: return True
    return None
def one_steps(t):
    if t == S: return
    a, b = L[t], R[t]
    h = head_step(t)
    if h is not None: yield h
    for a2 in one_steps(a): yield app(a2, b)
    for b2 in one_steps(b): yield app(a, b2)
def reducts(t, B):
    seen = {t}; frontier = [t]
    while frontier:
        nxt = []
        for u in frontier:
            for v in one_steps(u):
                if LV[v] <= B and v not in seen:
                    seen.add(v); nxt.append(v)
        frontier = nxt
    return seen
def joinable_bfs(t, u, B):
    return bool(reducts(t, B) & reducts(u, B))
# ---- self-prefixing test for a (candidate) periodic stream ----
def engine_and_block(t, K, s, p):
    """E_s (the stack above c_s at time K//2, as a term) and the block [c_{s+p}, ..., c_{s+1}] in application order"""
    us = head_items(t, K)
    st = spine(us[K // 2])                       # top first
    items = permanent_items(t, K)                # bottom first: items[0] = c_1
    q = len(items)
    assert s + p <= q
    # positions: c_i is st[len(st) - i]  (c_1 = st[-1])
    E = unspine(st[:len(st) - s])                # everything above c_s
    block = [st[len(st) - i] for i in range(s + p, s, -1)]   # c_{s+p} first ... c_{s+1} last
    return E, block
def apps(t, args):
    for a in args: t = app(t, a)
    return t
def self_prefix_test(t, K, s, p, fuel=24, B=24):
    E, block = engine_and_block(t, K, s, p)
    X = apps(E, block)
    r = conv(E, X, fuel)
    if r is None:
        bfs = joinable_bfs(E, X, max(LV[E], LV[X]) + B)
        return ('bfs-joined' if bfs else 'OPEN', LV[E], LV[X])
    return ('joined' if r else 'REFUTED', LV[E], LV[X])
# ---- lazy breadth-first INF comparison (port of stage413_lazy): stops at the first difference ----
from collections import deque
LZ_ITEMS = int(os.environ.get("HC_LZ_ITEMS", 12)); LZ_HORIZON = int(os.environ.get("HC_LZ_HORIZON", 120))  # Stage 430: a window shorter than a countdown cannot see its count
def node(t):
    n = nf(t)
    if n is not None: return ('N', n), []
    h = hnf(t)
    if h is not None:
        a = spine(h); return ('H', len(a)), a
    items = permanent_items(t, LZ_HORIZON)[:LZ_ITEMS]
    return ('L', len(items)), items
def lazy_compare(t, u, budget):
    q = deque([(t, u)]); n = 0
    while q and n < budget:
        x, y = q.popleft(); n += 1
        if x == y: continue
        kx, cx = node(x); ky, cy = node(y)
        if kx != ky: return ('differs', n)
        q.extend(zip(cx, cy))
    return ('agree', n)
