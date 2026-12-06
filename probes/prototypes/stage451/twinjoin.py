# join.py + the twin rule: app(tau_i, a) -> twinN(a) (Twins.lean twin1_app / twin2_app, generic in a)
import sys, json, time
from base import *
import join as J
import stage447_sep as P
T1S, T2S = 'S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'
# opaque-variable LO paths: represent V as a fresh marker in stage447 rep and reduce with stage447's own step_at
def var_paths(ts):
    V = ('V',)
    def isred(t):
        return isinstance(t, tuple) and len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 2 and isinstance(t[0][0], tuple) and len(t[0][0]) == 2 and t[0][0][0] == 'S'
    def lop(t, p=''):
        if not (isinstance(t, tuple) and len(t) == 2): return None
        if isred(t): return p
        return lop(t[0], p + 'L') or lop(t[1], p + 'R')
    def st(t, p):
        if p == '': x, y, z = t[0][0][1], t[0][1], t[1]; return ((x, z), (y, z))
        return (st(t[0], p[1:]), t[1]) if p[0] == 'L' else (t[0], st(t[1], p[1:]))
    t = (P.parse(ts), V); paths = []
    while True:
        p = lop(t)
        if p is None: return t, paths
        t = st(t, p); paths.append(p)
N1, PA1 = var_paths(T1S); N2, PA2 = var_paths(T2S)
assert N1 == N2, 'twins must share twinN'
def inst(n, a):
    if n == ('V',): return a
    if n == 'S': return 0
    return app(inst(n[0], a), inst(n[1], a))
def tw(t, p, steps, memo):
    # bottom-up: rewrite every applied twin occurrence (outermost-first after children) into twinN
    if t == 0: return 0
    f, a = fun(t), arg(t)
    if f == T1 or f == T2:
        a2 = tw(a, p + 'R', steps, memo)
        steps.extend(p + q for q in (PA1 if f == T1 else PA2))
        return inst(N1, a2)
    return app(tw(f, p + 'L', steps, memo), tw(a, p + 'R', steps, memo))
rows = [l for l in open(sys.argv[1]) if not l.startswith('#')]
want = set(int(x) for x in sys.argv[2].split(','))
for i, l in enumerate(rows, 1):
    if i not in want: continue
    parts = l.strip().split(' | '); s1, s2 = parts[0], parts[1]
    J.memo.clear(); J._nf.clear(); J._h.clear(); reset_tables(); J.cnt[0] = 0
    T1, T2 = parse(T1S), parse(T2S)
    t, u = parse(s1), parse(s2)
    # head-normalise one level and apply the twin rule everywhere, iterating
    st, su = [], []
    t2 = tw(t, '', st, {}); u2 = tw(u, '', su, {})
    J.PRE[0] = lambda x: tw(x, '', [], {})
    try: r = J.join(t2, u2, 30, 16)
    except J.Budget: r = 'budget'
    print(i, 'direct twin-rule:', r, len(st), len(su), flush=True)
