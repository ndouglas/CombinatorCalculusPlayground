import random
from collections import deque
from sk import *
def bfs(t, N, cap=600):
    seen = {t}; q = deque([t])
    while q and len(seen) < N:
        u = q.popleft()
        for r in reducts(u):
            if r not in seen and size(r) <= cap: seen.add(r); q.append(r)
    return seen
def gk(t):  # Gross-Knuth: contract all redexes of t (full development, innermost-first per node is a development)
    def dev(u):
        if isinstance(u, str): return u
        if is_redex(u):
            x = dev(u[0][0][1]); y = dev(u[0][1]); z = dev(u[1])
            return A(A(x, z), A(y, z))
        return A(dev(u[0]), dev(u[1]))
    return dev(t)
def lo(t):
    # leftmost-outermost step
    if isinstance(t, str): return None
    if is_redex(t): return contract(t)
    f = lo(t[0])
    if f is not None: return A(f, t[1])
    a = lo(t[1])
    return None if a is None else A(t[0], a)
def inner(t):
    if isinstance(t, str): return None
    f = inner(t[0])
    if f is not None: return A(f, t[1])
    a = inner(t[1])
    if a is not None: return A(t[0], a)
    return contract(t) if is_redex(t) else None
def seq(t, step, n, cap=200000):
    out = {t}
    for i in range(n):
        t = step(t)
        if t is None or size(t) > cap: break
        out.add(t)
    return out
B1 = bfs(T1, 150000); B2 = bfs(T2, 150000)
print('BFS reducts (size<=600):', len(B1), len(B2), 'common:', len(B1 & B2))
for nm, st, n in (('leftmost-outermost', lo, 400), ('innermost', inner, 400), ('Gross-Knuth', gk, 12)):
    s1 = seq(T1, st, n); s2 = seq(T2, st, n)
    allx = (s1 | B1); ally = (s2 | B2)
    print(nm, len(s1), len(s2), 'common with each other/BFS sets:', len(allx & ally))
random.seed(7)
r1 = set(); r2 = set()
def rstep(t):
    ps = []
    def rp(u, p):
        if isinstance(u, str): return
        if is_redex(u): ps.append(p)
        rp(u[0], p + (0,)); rp(u[1], p + (1,))
    rp(t, ())
    if not ps: return None
    p = random.choice(ps)
    def at(u, p):
        if not p: return contract(u)
        return A(at(u[0], p[1:]), u[1]) if p[0] == 0 else A(u[0], at(u[1], p[1:]))
    return at(t, p)
for tr in range(200):
    r1 |= seq(T1, rstep, 60, 5000); r2 |= seq(T2, rstep, 60, 5000)
print('random any-position:', len(r1), len(r2), 'common (incl BFS):', len((r1 | B1) & (r2 | B2)))
