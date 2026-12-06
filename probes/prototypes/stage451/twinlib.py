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

G = {}
def setup():
    global N1, PA1, N2, PA2, T1, T2
    N1, PA1 = var_paths(T1S); N2, PA2 = var_paths(T2S)
    assert N1 == N2, 'twins must share twinN'
    T1, T2 = parse(T1S), parse(T2S)
