# g7 part B(i): twins inside the known engine families.  Usage: g7_engines.py PAIR [B2]
import sys, time, json, resource, collections
import g7_hc as H, g7_lib as G
from g7_hc import S, Y, app, parse
pair = sys.argv[1]; B2 = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000
y1s, y2s = G.install(pair)
def A(*ts):
    t = ts[0]
    for u in ts[1:]: t = app(t, u)
    return t
c2 = parse('S (S S) (S S)')
def tower2(n, x):
    for _ in range(n): x = A(A(S, S), x)
    return x
def saw2F(j, b, y): return A(tower2(j, c2), tower2(b + 1, c2), y)
def saw2W(b, y, Z): return A(tower2(b, c2), y, Z)
w = parse('S (S (S S)) (S (S S))')
def tower(n, x):
    for _ in range(n): x = A(A(S, A(S, S)), x)
    return x
def sawB(k, z, y): return A(S, A(S, S), tower(k, w), z, y)
def sawZ(j, b): return A(S, A(S, S), tower(j, w), tower(b + 1, w))
def sawA(k, b, y): return sawB(k, tower(b + 1, w), y)
def sawR(b, y): return A(w, tower(b + 1, w), y)
def sawItem(j, b, y): return sawB(b, sawZ(j, b), y)
def eight():
    out = []
    def terms(n):
        if n == 1: return [S]
        return [app(a, b) for k in range(1, n) for a in terms(k) for b in terms(n - k)]
    allt = [H.show(t, 10**6) for t in terms(8)]
    for ts in allt:
        H.reset(); t = parse(ts)
        try: ok = len(H.head_items(t, 600)) > 600
        except H.BudgetExceeded: ok = True
        if ok: out.append(H.show(t))
    H.reset()
    return out
def leafsubst(t, i):
    """replace the i-th leaf (left to right) of t by Y"""
    cnt = [0]
    def go(t):
        if t < H.NATOMS:
            k = cnt[0]; cnt[0] += 1
            return Y if k == i else t
        return app(go(H.L[t]), go(H.R[t]))
    return go(t)
H.freeze()
EIGHT = None
ctxs = []   # (family, name, builder)
R3 = range(0, 4)
for j in R3:
    for b in R3:
        ctxs.append(('saw2F', f'F({j},{b},Y)', lambda j=j, b=b: saw2F(j, b, Y)))
        ctxs.append(('saw2F', f'F({j},{b},S) Y', lambda j=j, b=b: A(saw2F(j, b, S), Y)))
        ctxs.append(('saw2F', f'F({j},{b},Y) Y', lambda j=j, b=b: A(saw2F(j, b, Y), Y)))
        ctxs.append(('saw2F', f'F({j},{b},S Y)', lambda j=j, b=b: saw2F(j, b, A(S, Y))))
        ctxs.append(('saw2F', f'F({j},{b},S S Y)', lambda j=j, b=b: saw2F(j, b, A(S, S, Y))))
        ctxs.append(('saw2W', f'W({b},Y,F({j},{b},Y))', lambda j=j, b=b: saw2W(b, Y, saw2F(j, b, Y))))
        ctxs.append(('saw2W', f'W({b},S,Y)', lambda j=j, b=b: saw2W(b, S, Y)) if j == 0 else None)
        ctxs.append(('saw2W', f'W({b},Y,F({j},{b},S))', lambda j=j, b=b: saw2W(b, Y, saw2F(j, b, S))))
        ctxs.append(('sawA', f'A({j},{b},Y)', lambda j=j, b=b: sawA(j, b, Y)))
        ctxs.append(('sawA', f'A({j},{b},S) Y', lambda j=j, b=b: A(sawA(j, b, S), Y)))
        ctxs.append(('sawA', f'A({j},{b},S Y)', lambda j=j, b=b: sawA(j, b, A(S, Y))))
        ctxs.append(('sawA', f'Item({j},{b},Y)', lambda j=j, b=b: sawItem(j, b, Y)))
    ctxs.append(('sawA', f'R({j},Y)', lambda j=j: sawR(j, Y)))
ctxs.append(('sawA', 'T0[S:=Y] = S S S (S (S S)) (S (S S)) Y', lambda: A(S, S, S, A(S, A(S, S)), A(S, A(S, S)), Y)))
ctxs = [c for c in ctxs if c is not None]
EIGHT = eight()
print('eight-leaf no-hnf:', len(EIGHT), EIGHT, flush=True)
for xs in EIGHT:
    x = 'X'
    for nm, f in [('X Y', lambda xs=xs: A(parse(xs), Y)), ('X Y Y', lambda xs=xs: A(parse(xs), Y, Y)), ('X S Y', lambda xs=xs: A(parse(xs), S, Y)),
                  ('X Y S', lambda xs=xs: A(parse(xs), Y, S)), ('X (S Y)', lambda xs=xs: A(parse(xs), A(S, Y))), ('X (Y S)', lambda xs=xs: A(parse(xs), A(Y, S)))] + \
                 [(f'X[leaf{i}:=Y]', lambda xs=xs, i=i: leafsubst(parse(xs), i)) for i in range(8)]:
        ctxs.append(('eight', f'{nm} | X = {xs}', f))
print(pair, len(ctxs), 'contexts', flush=True)
t0 = time.time(); tally = collections.Counter(); shapes = collections.Counter()
for fam, name, f in ctxs:
    H.reset()
    try:
        y1 = parse(y1s); y2 = parse(y2s)
        sym = f()
        r = G.analyse(sym, y1, y2, 10_000, B2)
    except H.BudgetExceeded as e:
        r = {'cls': 'budget'}
    tally[(fam, r['cls'])] += 1
    if 'expose' in r and r['expose'][0] == 'expose': shapes[(r['expose'][1].split('.')[0] if False else r['expose'][2], r['expose'][3])] += 1
    print(json.dumps({'pair': pair, 'fam': fam, 'ctx': name, **{k: (list(v) if isinstance(v, tuple) else v) for k, v in r.items()}}), flush=True)
print('TALLY', pair, sorted(tally.items()), '%.0fs' % (time.time() - t0))
print('SHAPES', pair, shapes.most_common())
print('maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
