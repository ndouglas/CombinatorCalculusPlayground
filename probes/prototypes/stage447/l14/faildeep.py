# For FAIL pairs: (1) bigger budgets (G5, G6, value ladder with tmax 30, maxst 8000); (2) the ladder on REDUCTS
# (leftmost-outermost k steps, k = 4, 8, 16, 32; and 'hnf-inner': head-normalise the innermost spine-argument chain).
import sys, time, json
import sep
from sep import *
from gsep import gladder
def lo_step(t):
    if isinstance(t, str): return None
    if is_redex(t): return contract(t)
    f, a = t
    g = lo_step(f)
    if g is not None: return A(g, a)
    b = lo_step(a)
    if b is not None: return A(f, b)
    return None
def lo(t, k):
    for _ in range(k):
        u = lo_step(t)
        if u is None or size(u) > 400: break
        t = u
    return t
lines = [l for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2]):int(sys.argv[3])]
mode = sys.argv[4]
out = open(sys.argv[5], 'a')
for l in lines:
    a, b, lab = [x.strip() for x in l.split('|')]
    sep._tab.clear(); t1, t2 = parse(a), parse(b); t0 = time.time(); rec = {'label': lab, 'mode': mode}
    if mode == 'big':
        v, lev, log = gladder(t1, t2, hs=(5, 6), tmax=30)
        if v == 'FAIL':
            v, lev, log2 = ladder(t1, t2, maxst=8000, tmax=30); log += log2
        rec.update(verdict=v, level=lev, log=[list(map(str, x)) for x in log])
    else:
        rec['verdict'] = 'FAIL'
        for k in (4, 8, 16, 32, 64):
            u1, u2 = lo(t1, k), lo(t2, k)
            v, lev, log = gladder(u1, u2, hs=(0, 1, 2, 3), tmax=5)
            if v == "FAIL":
                v, lev, log2 = ladder(u1, u2, maxst=3000, tmax=5); log = log + log2
            if v != 'FAIL':
                rec.update(verdict=v, level=lev, k=k, u1=show(u1), u2=show(u2), size=[x for x in log if x[0] == lev][0][2:4]); break
    rec['sec'] = round(time.time() - t0, 1)
    out.write(json.dumps(rec) + '\n'); out.flush()
