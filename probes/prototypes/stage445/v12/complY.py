# Completion over {S,Y} with S-rule and delta: Y a -> twinN a; then check every term in L(q_C) has an unapplied Y.
import sys
from sk import *
K = int(sys.argv[1])
def cut(tr, k):
    if k == 0: return '*'
    if isinstance(tr, str): return tr
    return (cut(tr[0], k-1), cut(tr[1], k-1))
def leaf(c): return (c, c == 'Y')        # (trunc, flagU)
def appval(p, q):
    trp, fp = p; trq, fq = q
    return (cut((trp, trq), K), fq or (fp and trp != 'Y'))
D = {}; R = {}; changed = True
def addT(p, q, r):
    global changed
    s = D.setdefault((p, q), set())
    if r in s: return
    s.add(r); R.setdefault(r, set()).add((p, q)); changed = True
def nat(p, q):
    if not D.get((p, q)): addT(p, q, appval(p, q))
    return D[(p, q)]
def val(t):
    if isinstance(t, str): return leaf(t)
    p = val(t[0]); q = val(t[1]); r = appval(p, q); addT(p, q, r); return r
qC = val(CY); SV = leaf('S'); YV = leaf('Y')
def evalpat(pat, env):
    """pattern over 'S', vars; returns set of states (adding natural transitions on demand)"""
    if pat == 'S': return {SV}
    if isinstance(pat, str): return {env[pat]}
    a = evalpat(pat[0], env); b = evalpat(pat[1], env)
    out = set()
    for x in sorted(a, key=repr)[:1]:
        for y in sorted(b, key=repr)[:1]:
            out |= nat(x, y)
    return out
def P(s): return parse(s)
W = '(a (S a) (S a (S a)))'
TN = parse('a %s (a %s (S a %s))' % (W, W, W))
RHS_S = parse('x z (y z)')
def reaches(pat, env, q):
    # does some run of pat reach q (exact search over nondeterminism)
    def rs(p):
        if p == 'S': return {SV}
        if isinstance(p, str): return {env[p]}
        a = rs(p[0]); b = rs(p[1]); o = set()
        for x in a:
            for y in b: o |= D.get((x, y), set())
        return o
    return q in rs(pat)
def topadd(pat, env, q):
    a = evalpat(pat[0], env); b = evalpat(pat[1], env)
    addT(sorted(a, key=repr)[0], sorted(b, key=repr)[0], q)
it = 0
while changed:
    changed = False; it += 1
    for q in list(R):
        for (p1, z) in list(R.get(q, ())):
            if p1 == YV:
                env = {'a': z}
                if not reaches(TN, env, q): topadd(TN, env, q)
            for (p2, y) in list(R.get(p1, ())):
                for (p3, x) in list(R.get(p2, ())):
                    if p3 != SV: continue
                    env = {'x': x, 'y': y, 'z': z}
                    if not reaches(RHS_S, env, q): topadd(RHS_S, env, q)
    st = set(R) | {p for k in D for p in k}
    print('iter', it, 'states', len(st), 'trans', sum(len(v) for v in D.values()), flush=True)
    if len(st) > 20000: print('cap'); sys.exit()
# product with "unapplied-Y" tracker: (state, flagU, isY)
reach = {(SV, False, False), (YV, True, True)}; ch = True
while ch:
    ch = False; lst = list(reach)
    for (a, fa, ya) in lst:
        for (b, fb, yb) in lst:
            for r in D.get((a, b), ()):
                e = (r, fb or (fa and not ya), False)
                if e not in reach: reach.add(e); ch = True
print('some term in L(qC) with NO unapplied Y:', (qC, False, False) in reach)
