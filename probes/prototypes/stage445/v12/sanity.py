import pickle, random, sys
from sk import *
d = pickle.load(open('aut_K4.pkl','rb')); D = d['D']; q1=d['q1']; q2=d['q2']
SV = ('S','S',False,False)
memo = {}
def run(t):
    if t == 'S': return frozenset([SV])
    r = memo.get(t)
    if r is not None: return r
    a = run(t[0]); b = run(t[1]); out = set()
    for x in a:
        for y in b: out |= D.get((x, y), set())
    r = frozenset(out); memo[t] = r; return r
random.seed(1)
def redexpos(t, out, path=()):
    if isinstance(t, str): return
    if is_redex(t): out.append(path)
    redexpos(t[0], out, path+(0,)); redexpos(t[1], out, path+(1,))
def at(t, p, f):
    if not p: return f(t)
    return A(at(t[0], p[1:], f), t[1]) if p[0]==0 else A(t[0], at(t[1], p[1:], f))
stats = {}
for name, t0, mine, other in (('t1', T1, q1, q2), ('t2', T2, q2, q1)):
    ok = bad = cross = 0
    for trial in range(40):
        t = t0
        for step in range(150):
            ps = []; redexpos(t, ps)
            if not ps: break
            p = random.choice(ps); t = at(t, p, contract)
            if size(t) > 3000: break
            st = run(t)
            if mine in st: ok += 1
            else: bad += 1
            if other in st: cross += 1
    print(name, 'reducts checked', ok+bad, 'in own language', ok, 'NOT', bad, 'in other language', cross)
