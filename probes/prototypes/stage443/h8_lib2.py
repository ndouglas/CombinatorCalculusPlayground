# h8 v2: compositional kinds over the hash-consed DAG, with a two-level store (level 0: enumerated terms; level 1:
# the walk of the current term; scratch: one candidate's work, rolled back LIFO after each candidate).
import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage416_hc as H
from stage416_hc import S, L, R, LV, APPD, app, spine, head_step, show
from collections import deque
HC = 600; ITEMS = 12; CAP = 200_000
KW = {}; KS = {}          # kind memo: warm (level-1 ids, refs level-1) / scratch
NFW = {}; NFS = {}
AG = {}
LEVEL1 = [0, 0]            # (len(L), len(APPD)) at the level-1 mark
class Cap(Exception): pass
def live(): return len(L) - H.BASE[0]
def reset_term():
    H.reset(); KW.clear(); KS.clear(); NFW.clear(); NFS.clear(); AG.clear(); LEVEL1[0] = 0
def mark_level1():
    LEVEL1[0] = len(L); LEVEL1[1] = len(APPD)
    promote()
def promote():
    n1 = LEVEL1[0]
    for k, v in KS.items():
        if k < n1 and all(x < n1 for x in v[1]): KW[k] = v
    for k, v in NFS.items():
        if k < n1: NFW[k] = v
    KS.clear(); NFS.clear()
GC = 100_000
def rollback(force=False):
    """drop scratch nodes made since the level-1 mark (only once live nodes exceed GC, unless forced);
    keep level-1 kinds whose references are level-1"""
    n1, a1 = LEVEL1
    if not force and live() < GC: return
    promote(); AG.clear()
    if len(L) == n1: return
    del L[n1:]; del R[n1:]; del LV[n1:]
    while len(APPD) > a1: APPD.popitem()
    for d in (H._hs, H._lo, H._nf, H._h): d.clear()
def getk(x):
    r = KW.get(x)
    return r if r is not None else KS.get(x)
def is_nf(x):
    r = NFW.get(x)
    if r is None: r = NFS.get(x)
    if r is not None: return r
    sp = spine(x)
    r = len(sp) < 3 and all(is_nf(a) for a in sp)
    NFS[x] = r
    return r
def kind(x):
    """('H', args) hnf found / ('L', items bottom-first, horizon) no hnf found within the horizon.
    Compositional: X no-hnf => X a no-hnf with items [a] + items(X) (block permanence); X ->h* S p q => X a ->h p a (q a)."""
    r = getk(x)
    if r is not None: return r
    sp = spine(x)
    if len(sp) < 3:
        r = ('H', tuple(sp))
    else:
        kX = kind(L[x]); a = R[x]
        if kX[0] == 'L':
            r = ('L', ((a,) + kX[1])[:ITEMS], kX[2])
        elif len(kX[1]) < 2:
            r = ('H', kX[1] + (a,))
        else:
            p, q = kX[1]
            r = run(app(app(p, a), app(q, a)))
    KS[x] = r
    return r
def run(w):
    """head-run w up to HC steps on a list stack (top of spine = end of list, so a step costs O(|spine(x)|), not
    O(|spine|)); at each step look up the memoised kind of the 3-argument core S a1 a2 a3"""
    st = spine(w)[::-1]
    mid = None; m = 10**9; steps = 0; j = 0
    while True:
        if len(st) < 3:
            return ('H', tuple(st[::-1]))
        if j >= HC // 2:
            if mid is None: mid = list(st)
            m = min(m, len(st))
        if j >= HC: break
        c = app(app(app(S, st[-1]), st[-2]), st[-3])
        k = getk(c) if j > 0 else None
        if k is not None:
            if k[0] == 'L':
                return ('L', (tuple(st[:-3]) + k[1])[:ITEMS], k[2] + j)
            del st[-3:]; st.extend(k[1][::-1]); j += 1
            continue
        if live() > CAP: raise Cap()
        x = st.pop(); y = st.pop(); z = st.pop()
        st.append(app(y, z)); st.append(z); st.extend(spine(x)[::-1])
        j += 1
    q = max(m - 3, 0)
    return ('L', tuple(mid[:q][:ITEMS]), HC)
def kindtag(k): return k[0] if k[0] == 'L' else ('H', len(k[1]))
def children(k): return k[1]
def agree(x, y, d):
    if d == 0 or x == y: return True
    key = (x, y, d); r = AG.get(key)
    if r is not None: return r
    kx, ky = kind(x), kind(y)
    if kindtag(kx) != kindtag(ky): r = False
    elif kx[0] == 'H' and is_nf(x) and is_nf(y): r = False
    else: r = all(agree(a, b, d - 1) for a, b in zip(kx[1], ky[1]))
    if len(AG) > 2_000_000: AG.clear()
    AG[key] = r
    return r
def agree_depth(x, y, dmax):
    for d in range(1, dmax + 1):
        if not agree(x, y, d): return d - 1
    return dmax
def lazy(x, y, budget):
    q = deque([(x, y, 0)]); n = 0; dd = 0
    while q and n < budget:
        a, b, dep = q.popleft(); n += 1; dd = dep
        if a == b: continue
        ka, kb = kind(a), kind(b)
        if kindtag(ka) != kindtag(kb) or (ka[0] == 'H' and is_nf(a) and is_nf(b)): return ('differs', n, dep)
        q.extend((p, r, dep + 1) for p, r in zip(ka[1], kb[1]))
    return ('agree', n, dd)
def head_seq(x, n, cap=None):
    out = [x]; u = x
    for _ in range(n):
        if cap and live() > cap: break
        u = head_step(u)
        if u is None: break
        out.append(u)
    return out
def join(x, y, steps=3000, fuel=60):
    sx = head_seq(x, steps, CAP); sy = set(head_seq(y, steps, CAP))
    for k, z in enumerate(sx):
        if z in sy: return ('literal', k)
    try:
        r = H.conv(x, y, fuel)
    except RecursionError:
        r = None
    return ('conv', fuel) if r is True else None
def subterms_of(states):
    seen = set(); st = []
    for s in states:
        if s != S: st.append(L[s]); st.append(R[s])
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x)
        if x != S: st.append(L[x]); st.append(R[x])
    return seen
