import sys, time
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/l14')
sys.setrecursionlimit(1000000)
import sep
from sep import A, parse, show, size, is_redex, contract, reducts, check, reach_pairs, Cap
from gsep import gcomplete, gladder
S = 'S'
def ap(*xs):
    t = xs[0]
    for x in xs[1:]: t = A(t, x)
    return t
def spine(t):
    args = []
    while not isinstance(t, str): args.append(t[1]); t = t[0]
    return t, args[::-1]
def lo_step(t):
    # leftmost-outermost, iterative-ish
    if isinstance(t, str): return None
    if is_redex(t): return contract(t)
    f, a = t
    g = lo_step(f)
    if g is not None: return A(g, a)
    b = lo_step(a)
    if b is not None: return A(f, b)
    return None
def head_step(t):
    h, args = spine(t)
    if len(args) >= 3:
        x, y, z = args[:3]
        return ap(x, z, A(y, z), *args[3:])
    return None
def sizecap(t, cap):
    # size with early exit
    st = [t]; n = 0
    seen = {}
    def sz(u):
        if isinstance(u, str): return 1
        r = seen.get(u)
        if r is None:
            r = sz(u[0]) + sz(u[1]); seen[u] = r
        return r
    return sz(t)
def g0(t1, t2, h=0, tmax=60, maxst=20000, maxtr=400000):
    t0 = time.time()
    try:
        D, SV, q1, q2, ns, nt, it = gcomplete(t1, t2, h, maxst=maxst, maxtr=maxtr, tmax=tmax)
    except Cap as e:
        return ('CAP', str(e), round(time.time()-t0, 2))
    if (q1, q2) in reach_pairs(D, SV, tmax=tmax):
        return ('MERGED', ns, nt, round(time.time()-t0, 2))
    ck = check(D, SV, q1, q2, t1, t2)
    return ('SEP' if ck == 'OK' else 'BUG:'+ck, ns, nt, round(time.time()-t0, 2))
