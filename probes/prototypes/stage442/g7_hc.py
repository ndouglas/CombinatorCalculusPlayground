# g7: hash-consed S-terms with extra inert ATOMS (variables / an opaque twin symbol Y).
# A port of probes/stage416_hc.py (same head_step / lo_step / nf / hnf / permanent_items / lazy_compare / conv),
# generalised so that ids < NATOMS are atoms; only atom 0 (S) fires.  freeze()/reset() as in stage416_hc.
import os, sys, hashlib
from collections import deque
sys.setrecursionlimit(1000000)
S = 0; V0 = 1; V1 = 2; Y = 3; NATOMS = 4
ANAME = ['S', 'v0', 'v1', 'Y']
L = [None] * NATOMS; R = [None] * NATOMS; LV = [1] * NATOMS; APP = {}; APPD = {}; BASE = [0]
NODE_BUDGET = int(os.environ.get('G7_NODE_BUDGET', 1_500_000))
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
def freeze(): BASE[0] = len(L)
def reset():
    n = BASE[0]
    if n == 0: return
    del L[n:]; del R[n:]; del LV[n:]; APPD.clear()
    for d in (_hs, _lo, _nf, _h, _mh): d.clear()
def scratch(): return len(L) - BASE[0]
MEMO_LIMIT = 300_000
def _memo(d, k, v):
    if len(d) >= MEMO_LIMIT: d.clear()
    d[k] = v; return v
def spine(t):
    args = []
    while t >= NATOMS:
        args.append(R[t]); t = L[t]
    return args[::-1]
def head(t):
    while t >= NATOMS: t = L[t]
    return t
def unspine(h, args):
    for a in args: h = app(h, a)
    return h
def show(t, cap=400):
    out = []
    def go(t, paren):
        if len(out) > cap: return
        if t < NATOMS: out.append(ANAME[t]); return
        if paren: out.append('(')
        go(L[t], False); out.append(' '); go(R[t], True)
        if paren: out.append(')')
    go(t, False)
    s = ''.join(out)
    return s if len(s) <= cap else s[:cap] + '…'
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def atom():
        tk = toks[pos[0]]; pos[0] += 1
        if tk == '(':
            t = expr(); pos[0] += 1; return t
        return ANAME.index(tk)
    def expr():
        t = atom()
        while pos[0] < len(toks) and toks[pos[0]] != ')': t = app(t, atom())
        return t
    return expr()
def subst(t, a, b, memo=None):
    """replace atom a by term b"""
    if memo is None: memo = {}
    if t == a: return b
    if t < NATOMS: return t
    r = memo.get(t)
    if r is None:
        r = app(subst(L[t], a, b, memo), subst(R[t], a, b, memo)); memo[t] = r
    return r
YRULE = [None]   # optional derived rule  Y x -> N[x]  (N a term over V0): the twins' common reduct
def set_yrule(nstr):
    """call BEFORE freeze(); nstr is the common nf of y1 v0 / y2 v0"""
    YRULE[0] = parse(nstr) if nstr else None
_hs = {}
def head_step(t):
    if t in _hs: return _hs[t]
    hd = head(t)
    if hd == Y and YRULE[0] is not None and t >= NATOMS:
        a = spine(t)
        r = subst(YRULE[0], V0, a[0], {})
        for w in a[1:]: r = app(r, w)
        return _memo(_hs, t, r)
    if hd != S: return _memo(_hs, t, None)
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
    if t < NATOMS: r = None
    else:
        h = head(t); a = spine(t)
        if (h == S and len(a) >= 3) or (h == Y and YRULE[0] is not None and a): r = head_step(t)
        else:
            r = None
            for i, x in enumerate(a):
                y = lo_step(x)
                if y is not None:
                    a2 = list(a); a2[i] = y; r = unspine(h, a2); break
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
    if len(us) <= K: return []
    m = min(len(spine(u)) for u in us[K // 2:])
    st = spine(us[K // 2])
    q = max(m - 3, 0)
    return st[len(st) - q:][::-1]
LZ_ITEMS = int(os.environ.get("HC_LZ_ITEMS", 12)); LZ_HORIZON = int(os.environ.get("HC_LZ_HORIZON", 120))
def node(t):
    n = nf(t)
    if n is not None: return ('N', n), []
    h = hnf(t)
    if h is not None:
        a = spine(h); return ('H', head(h), len(a)), a
    items = permanent_items(t, LZ_HORIZON)[:LZ_ITEMS]
    return ('L', len(items)), items
def lazy_compare(t, u, budget, want_path=False):
    """BFS INF comparison (stage416_hc.lazy_compare). Returns (verdict, nodes, info);
    info for 'differs' = (path, x, y, kx, ky) — path = list of (kind, child index) from the root."""
    q = deque([(t, u, ())]); n = 0
    while q and n < budget:
        x, y, p = q.popleft(); n += 1
        if x == y: continue
        kx, cx = node(x); ky, cy = node(y)
        if kx != ky: return ('differs', n, (p, x, y, kx, ky))
        q.extend((a, b, p + ((kx[0], i),)) for i, (a, b) in enumerate(zip(cx, cy)))
    return ('agree', n, None)
def conv(t, u, fuel, depth=6):
    if t == u: return True
    nt, nu = nf(t), nf(u)
    if nt is not None and nu is not None: return nt == nu
    if (nt is None) != (nu is None): return False
    if depth == 0: return None
    ht, hu = hnf(t), hnf(u)
    if ht is not None and hu is not None:
        if head(ht) != head(hu): return False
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
    for tk in ts:
        for ul in us:
            if head(tk) != head(ul): continue
            a, b = spine(tk), spine(ul)
            if len(a) != len(b): continue
            ok = True
            for x, y in zip(a, b):
                r = conv(x, y, max(fuel // 2, 4), depth - 1)
                if r is not True: ok = False; break
            if ok: return True
    return None
_mh = {}
def mhash(t):
    """Merkle digest of a term (DAG-memoised)"""
    if t < NATOMS: return ANAME[t]
    r = _mh.get(t)
    if r is None:
        r = hashlib.blake2b((mhash(L[t]) + '|' + mhash(R[t])).encode(), digest_size=12).hexdigest()
        _mh[t] = r
    return r
def occurs(t, a, memo=None):
    if memo is None: memo = {}
    if t == a: return True
    if t < NATOMS: return False
    r = memo.get(t)
    if r is None:
        r = occurs(L[t], a, memo) or occurs(R[t], a, memo); memo[t] = r
    return r
def unapplied(t, a, memo=None):
    """does atom a occur in t NOT as the head of an application spine with >= 1 argument?"""
    if memo is None: memo = {}
    if t == a: return True
    if t < NATOMS: return False
    r = memo.get(t)
    if r is None:
        h = head(t); args = spine(t)
        r = any(unapplied(x, a, memo) for x in args)   # head == a is applied; head == S fine
        memo[t] = r
    return r
