# Stage 413: THE INFINITE-SPINE INVARIANT for no-hnf S-terms, and a standardization-based convertibility search.
# Facts used (paper-level, see ledger): head steps of a no-hnf term t: S a1 a2 a3 R -> a1 a3 (a2 a3) R (stack: pop 3, push
# spine(a1) ++ [a3, a2 a3]); items below the minimal future spine length - 3 are PERMANENT; every reduct v of t is an
# internal reduct of some head reduct t_k, and internal reductions never remove dips of the spine profile (a skipped step is
# always a peak), so permanent items of v are reducts of permanent items of t. Hence t ~ u  ==>  INF(t) = INF(u), where
# INF(t) = the infinite spine of permanent items (each item itself replaced by its own INF / normal form).
import sys, itertools
from stage412_conv_probe import S, terms, spine, unspine, head_step, show, leaves, lo_step
sys.setrecursionlimit(1000000)
NF_STEPS, NF_SIZE, HCAP = 3000, 400, 300
MEMO_LIMIT = 500_000  # cache entries per dict; clearing only costs recomputation, never changes results
def _memo(d, k, v):
    if len(d) >= MEMO_LIMIT: d.clear()
    d[k] = v; return v
_nf = {}
def nf(t):
    """normal form, or None if the LO run exceeds caps (treated as divergent — heuristic as in every census here)"""
    if t in _nf: return _nf[t]
    u = t
    for _ in range(NF_STEPS):
        v = lo_step(u)
        if v is None: return _memo(_nf, t, u)
        if leaves(v) > NF_SIZE: return _memo(_nf, t, None)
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
def reset(): _nf.clear(); _h.clear()
def head_items(t, K):
    """spine-length profile and the stack at each step"""
    us = [t]; u = t
    for _ in range(K):
        u = head_step(u); us.append(u)
    return us
def permanent_items(t, K):
    """items of t_{K//2} that are never consumed during steps K//2..K (depth <= min spine - 3), bottom first"""
    us = head_items(t, K)
    m = min(len(spine(u)) for u in us[K // 2:])
    st = spine(us[K // 2])                 # top-first: st[0] is the first argument, st[-1] the bottom of the stack
    q = max(m - 3, 0)
    return st[len(st) - q:][::-1]          # the bottom q items, listed bottom first (BUG FIXED Stage 413: was st[:q], the TOP items)
def INF(t, d, K=120):
    """approximant of the infinitary normal form: nf | ('H', ...) hnf with INF args | ('L', items...) infinite spine"""
    if d == 0: return '*'
    n = nf(t)
    if n is not None: return ('N', n)
    h = hnf(t)
    if h is not None:
        return ('H',) + tuple(INF(a, d - 1, K) for a in spine(h))
    return ('L',) + tuple(INF(a, d - 1, K) for a in permanent_items(t, K))
def conv(t, u, fuel, depth=6):
    """sound semi-decision: True = joinable (certificate found), False = proved non-convertible, None = unknown"""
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
    # both no-hnf: look for k, l with equal spine lengths and pairwise convertible items
    ts = head_items(t, fuel); us = head_items(u, fuel)
    unknown = False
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
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    FUEL = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    nohnf = [t for t in allt if nf(t) is None and hnf(t) is None]
    div = [t for t in allt if nf(t) is None]
    print(f"terms <= {N}: {len(allt)}; divergent {len(div)}; no-hnf {len(nohnf)}")
    # spine growth check
    bad = [t for t in nohnf if min(len(spine(u)) for u in head_items(t, 1000)[500:]) < 10]
    print(f"no-hnf terms whose spine length dips below 10 during head steps 500..1000: {len(bad)}")
    classes = {}
    for t in div: classes.setdefault(INF(t, D), []).append(t)
    print(f"INF_{D} classes among divergent terms: {len(classes)} (sizes: {sorted((len(v) for v in classes.values()), reverse=True)[:15]})")
    joined = unknown = refuted = 0; ex = []
    for key, ts in classes.items():
        for t, u in itertools.combinations(ts, 2):
            r = conv(t, u, FUEL)
            if r is True: joined += 1
            elif r is False: refuted += 1
            else:
                unknown += 1
                if len(ex) < 10: ex.append((t, u))
    print(f"INF-equal divergent pairs: joined {joined}, refuted {refuted}, unknown {unknown}")
    for t, u in ex: print("   unknown:", show(t), " ~? ", show(u))
