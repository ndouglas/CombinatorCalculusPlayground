from base import *
import sys, time
def lo_nf(t, steps=400, szcap=4000):
    # leftmost-outermost normal form within caps, else None (recursive on hash-consed ints)
    for _ in range(steps):
        p = lo_step(t)
        if p is None: return t
        t = p
        if size(t) > szcap: return None
    return None
def lo_step(t):
    if t == 0: return None
    if is_redex(t): return contract(t)
    f = lo_step(fun(t))
    if f is not None: return app(f, arg(t))
    a = lo_step(arg(t))
    if a is not None: return app(fun(t), a)
    return None
_nf = {}; _h = {}
def nf(t):
    if t not in _nf: _nf[t] = lo_nf(t)
    return _nf[t]
def hnf(t, cap=300, szcap=200000):
    if t in _h: return _h[t]
    u = t; r = None
    for k in range(cap):
        v = head_step(u)
        if v is None: r = u; break
        if size(v) > szcap: break
        u = v
    _h[t] = r; return r
PRESTEPS = [None]   # PRESTEPS[0](t, steps) -> t' appending paths, or None
def heads_rec(t, K):
    out = [(t, [])]; steps = []
    for _ in range(K):
        n = len(spine(t))
        v = head_step(t)
        if v is None or size(v) > 200000: break
        steps = steps + ['L' * (n - 3)]
        if PRESTEPS[0] is not None:
            extra = []; v = PRESTEPS[0](v, extra); steps = steps + extra
        t = v
        out.append((t, steps))
    return out
def heads(t, K):
    return [x for x, _ in heads_rec(t, K)]
memo = {}
class Budget(Exception): pass
cnt = [0]
def join(t, u, d, K):
    if t == u: return True
    key = (t, u, d)
    if key in memo: return memo[key]
    cnt[0] += 1
    if cnt[0] > 200000: raise Budget()
    memo[key] = None
    r = _join(t, u, d, K)
    memo[key] = r; return r
PRE = [None]
def _join(t, u, d, K):
    if PRE[0] is not None:
        t2, u2 = PRE[0](t), PRE[0](u)
        if (t2, u2) != (t, u): return join(t2, u2, d, K)
    nt, nu = nf(t), nf(u)
    if nt is not None and nu is not None: return nt == nu
    if d == 0: return None
    ht, hu = hnf(t), hnf(u)
    if ht is not None and hu is not None:
        a, b = spine(ht), spine(hu)
        if len(a) != len(b): return False
        res = True
        for x, y in zip(a, b):
            r = join(x, y, d - 1, K)
            if r is not True: return r if r is False else None
        return True
    if (ht is None) != (hu is None): return None
    ts, us = heads(t, K), heads(u, K)
    for i, x in enumerate(ts):
        for j, y in enumerate(us):
            if i + j > K: continue
            a, b = spine(x), spine(y)
            if len(a) != len(b): continue
            ok = True
            for p, q in zip(a, b):
                if join(p, q, d - 1, K) is not True: ok = False; break
            if ok: return True
    return None
if __name__ == '__main__':
    f = sys.argv[1]
    for i, l in enumerate(open(f)):
        if l.startswith('#'): continue
        parts = l.strip().split(' | ')
        s1, s2 = parts[0], parts[1]
        memo.clear(); _nf.clear(); _h.clear(); reset_tables(); cnt[0] = 0; t0 = time.time()
        try: r = join(parse(s1), parse(s2), 30, 16)
        except Budget: r = 'budget'
        print(i, r, '%.1fs' % (time.time() - t0), (parts[2][:40] if len(parts) > 2 else ''), flush=True)
