# Turn join.py's True verdicts into explicit reduction sequences, replayed by stage447_sep.replay on the ORIGINAL pair.
import sys, json, time
from base import *
import join as J
import stage447_sep as P
def lo_path(t):
    st = [(t, '')]
    while st:
        v, p = st.pop()
        if v == 0: continue
        if is_redex(v): return p
        st.append((arg(v), p + 'R')); st.append((fun(v), p + 'L'))
    return None
def step(t, p):
    if p == '':
        return contract(t)
    if p[0] == 'L': return app(step(fun(t), p[1:]), arg(t))
    return app(fun(t), step(arg(t), p[1:]))
def to_nf(t):
    steps = []
    while True:
        p = lo_path(t)
        if p is None: return t, steps
        t = step(t, p); steps.append(p)
def head_steps(t, k):
    steps = []
    for _ in range(k):
        n = len(spine(t)); steps.append('L' * (n - 3)); t = head_step(t)
    return t, steps
def pos(n, k): return 'L' * (n - 1 - k) + 'R'
TWIN = [False]
def W(t, u, d, K):
    if t == u: return t, [], []
    if TWIN[0]:
        import twinlib as TL
        s0, r0 = [], []
        t2, u2 = TL.tw(t, '', s0, {}), TL.tw(u, '', r0, {})
        if (t2, u2) != (t, u):
            c, a, b = W(t2, u2, d, K); return c, s0 + a, r0 + b
    nt, nu = J.nf(t), J.nf(u)
    if nt is not None and nu is not None:
        a, sa = to_nf(t); b, sb = to_nf(u); assert a == b; return a, sa, sb
    ht, hu = J.hnf(t), J.hnf(u)
    if ht is not None and hu is not None:
        pairs = [(t, u, 0, 0)]
    else:
        ts, us = J.heads(t, K), J.heads(u, K); pairs = []
        for i, x in enumerate(ts):
            for j, y in enumerate(us):
                if i + j <= K and len(spine(x)) == len(spine(y)): pairs.append((x, y, i, j))
    for x, y, i, j in pairs:
        if ht is not None and hu is not None:
            x, y = ht, hu
            _, st = head_steps(t, 10**9 if False else count_to(t, ht)); _, su = head_steps(u, count_to(u, hu))
        else:
            st = J.heads_rec(t, i)[i][1]; su = J.heads_rec(u, j)[j][1]
        a, b = spine(x), spine(y)
        if not all(J.join(p, q, d - 1, K) is True for p, q in zip(a, b)): continue
        n = len(a); items = []
        st, su = list(st), list(su)
        for k, (p, q) in enumerate(zip(a, b)):
            c, sp, sq = W(p, q, d - 1, K)
            items.append(c); st += [pos(n, k) + s for s in sp]; su += [pos(n, k) + s for s in sq]
        return unspine(items), st, su
    raise AssertionError('no witness')
def count_to(t, h):
    k = 0
    while t != h: t = head_step(t); k += 1
    return k
out = []
f = sys.argv[1]
for i, l in enumerate(open(f)):
    if l.startswith('#'): continue
    parts = l.strip().split(' | '); s1, s2 = parts[0], parts[1]
    J.memo.clear(); J._nf.clear(); J._h.clear(); reset_tables(); J.cnt[0] = 0
    if len(sys.argv) > 3:
        import twinlib as TL
        TWIN[0] = True; TL.setup(); J.PRE[0] = lambda x: TL.tw(x, '', [], {}); J.PRESTEPS[0] = lambda x, st: TL.tw(x, '', st, {})
        if i not in set(int(x) for x in sys.argv[3].split(',')): continue
    t, u = parse(s1), parse(s2)
    try: r = J.join(t, u, 30, 16)
    except J.Budget: r = 'budget'
    if r is not True:
        print(i, 'not joined', r, flush=True); continue
    J.cnt[0] = -10**9
    c, st, su = W(t, u, 30, 16)
    pt, pu = P.parse(s1), P.parse(s2)
    rt, ru = P.replay(pt, st), P.replay(pu, su)
    ok = rt == ru
    print(i, 'REPLAYED-COMMON-REDUCT' if ok else 'REPLAY-MISMATCH', len(st), len(su), P.size(rt), parts[2][:30] if len(parts) > 2 else '', flush=True)
    out.append({'row': i, 't': s1, 'u': s2, 'steps_t': st, 'steps_u': su, 'ok': ok, 'label': parts[2] if len(parts) > 2 else ''})
json.dump(out, open(sys.argv[2], 'w'))
