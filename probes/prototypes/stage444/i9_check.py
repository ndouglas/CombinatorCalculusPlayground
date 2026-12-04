# check the two structural facts behind the level-1 proof, on unmarked real head reductions (3000 steps):
# (a) a root step k whose predecessor k-1 is not a root step has x_{k-1} = S, p_k = z_{k-1}, q_k = app(y_{k-1}, z_{k-1})
# (b) consecutive root steps k-1, k: p_k is the first spine argument of p_{k-1} (a proper subterm)
# (c) marked runs: once q_k b_k carries (useful root step), the run is exposed (never absorbed / never held)
import sys, json, resource
sys.setrecursionlimit(100000)
from i9_lib import Store, positions, replace_at, run, analyse, Y, S
import i9_drive_load as LD
INF = 1 << 30
def steps_of(st, t, N=3000):
    h, a = st.spine(t); stk = list(a); out = []
    for k in range(N):
        if h != S or len(stk) < 3: break
        L = len(stk); x = stk.pop(); y = stk.pop(); z = stk.pop()
        out.append((L, x, y, z))
        stk.append(st.app(y, z)); stk.append(z)
        hx, ax = st.spine(x); stk.extend(ax); h = hx
    return out
ca = cb = fa = fb = 0
for src, stride in (('h8', 1), ('rnd', 1), ('a3', 1)):
    for tid, s in LD.load(src)[::stride]:
        st = Store(); t = st.parse(s)
        sq = steps_of(st, t); n = len(sq)
        SM = [INF] * (n + 1)
        for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], sq[k][0])
        root = [sq[k][0] == SM[k] for k in range(n)]
        for k in range(1, n - 100):
            if not root[k]: continue
            L, p, q, b = sq[k]
            Lp, xp, yp, zp = sq[k - 1]
            if root[k - 1]:
                cb += 1
                hp, ap = st.spine(xp)
                if not (ap and p == ap[-1]): fb += 1
            else:
                ca += 1
                if not (xp == S and p == zp and q == st.app(yp, zp)): fa += 1
print('(a) root steps after non-root:', ca, 'failures', fa)
print('(b) consecutive root-step pairs:', cb, 'failures', fb)
print('peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)
