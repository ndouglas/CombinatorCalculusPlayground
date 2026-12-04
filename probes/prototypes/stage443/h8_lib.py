# h8: INF-screened deep reduct-spiral search (F6 Spike 2). Built on probes/stage416_hc (hash-consed S-terms).
import sys, os
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage416_hc as H
from stage416_hc import S, L, R, LV, app, spine, head_step, show
from collections import deque
HC = 600        # head-step horizon for kind(): hnf test and permanent-item window (items read at HC//2)
ITEMS = 12      # items compared per head-divergent node
_kind = {}
def reset():
    H.reset(); _kind.clear(); _agree.clear(); _isnf.clear()
def live():
    return len(L) - H.BASE[0]
def kind(x):
    """('H', n, args) if x reaches an hnf within HC head steps; ('L', items bottom-first) otherwise.
    Items: bottom args of the state at step HC//2 lying below min spine length over steps HC//2..HC (minus 3),
    i.e. below an engine with no hnf for >= HC//2 steps."""
    r = _kind.get(x)
    if r is not None: return r
    u = x; sp = spine(u)
    if len(sp) < 3:
        r = ('H', len(sp), sp)
    else:
        mid = None; m = 10**9; hit = None
        for j in range(HC + 1):
            if j == HC // 2: mid = u
            if j >= HC // 2: m = min(m, len(spine(u)))
            if j == HC: break
            v = head_step(u)
            if v is None:
                hit = u; break
            u = v
        if hit is not None:
            a = spine(hit); r = ('H', len(a), a)
        else:
            st = spine(mid); q = max(m - 3, 0)
            r = ('L', tuple(st[len(st) - q:][::-1][:ITEMS]))
    if len(_kind) > 400_000: _kind.clear()
    _kind[x] = r
    return r
_isnf = {}
def is_nf(x):
    """literally normal: no node has spine length >= 3"""
    st = [x]; seen = []
    # iterative: x is nf iff spine(x) < 3 and all spine args nf
    r = _isnf.get(x)
    if r is not None: return r
    sp = spine(x)
    r = len(sp) < 3 and all(is_nf(a) for a in sp)
    _isnf[x] = r
    return r
_agree = {}
def agree(x, y, d):
    """necessary condition for x ~ y (sound modulo the HC-horizon head-divergence of 'L' nodes): INF types agree to depth d"""
    if d == 0 or x == y: return True
    key = (x, y, d)
    r = _agree.get(key)
    if r is not None: return r
    kx, ky = kind(x), kind(y)
    if kx[0] != ky[0]: r = False
    elif kx[0] == 'H':
        if kx[1] != ky[1]: r = False
        elif is_nf(x) and is_nf(y): r = False          # distinct normal forms (x != y)
        else: r = all(agree(a, b, d - 1) for a, b in zip(kx[2], ky[2]))
    else:
        r = all(agree(a, b, d - 1) for a, b in zip(kx[1], ky[1]))
    if len(_agree) > 400_000: _agree.clear()
    _agree[key] = r
    return r
def agree_depth(x, y, dmax):
    for d in range(1, dmax + 1):
        if not agree(x, y, d): return d - 1
    return dmax
def lazy(x, y, budget):
    """breadth-first version of agree (no depth cap), min-count item alignment; ('differs'|'agree', nodes, depth)"""
    q = deque([(x, y, 0)]); n = 0; dd = 0
    while q and n < budget:
        a, b, dep = q.popleft(); n += 1; dd = dep
        if a == b: continue
        ka, kb = kind(a), kind(b)
        if ka[0] != kb[0]: return ('differs', n, dep)
        if ka[0] == 'H':
            if ka[1] != kb[1] or (is_nf(a) and is_nf(b)): return ('differs', n, dep)
            q.extend((p, r, dep + 1) for p, r in zip(ka[2], kb[2]))
        else:
            q.extend((p, r, dep + 1) for p, r in zip(ka[1], kb[1]))
    return ('agree', n, dd)
def head_seq(x, n):
    out = [x]; u = x
    for _ in range(n):
        u = head_step(u)
        if u is None: break
        out.append(u)
    return out
def join(x, y, steps=3000, fuel=60):
    """sound join certificate: a literal common head reduct within `steps`, or stage416 conv (certified True only)"""
    sx = head_seq(x, steps); sy = set(head_seq(y, steps))
    for k, z in enumerate(sx):
        if z in sy: return ('literal', k)
    r = H.conv(x, y, fuel)
    if r is True: return ('conv', fuel)
    return None
def subterms_of(states):
    """distinct proper subterms (DAG ids) of all states"""
    seen = set(); st = []
    for s in states:
        if s != S: st.append(L[s]); st.append(R[s])
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x)
        if x != S: st.append(L[x]); st.append(R[x])
    return seen
