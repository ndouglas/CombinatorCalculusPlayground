# symbolic epoch check for the 6321 template: start at G M_0 X with X = G^r v1 (v1 an inert variable standing for
# M_{m-r}); follow the canonical path; label nodes as G (G^a v1 | M_a) (G^b v1 | M_b)
from j10_lib import *
st = Store(); sub = st.parse('S (S S)')
G = st.parse('S S Y'); M = [st.parse('S Y (S S Y)')]
for i in range(20): M.append(st.app(G, M[-1]))
V = [3]
for i in range(20): V.append(st.app(G, V[-1]))      # V[a] = G^a v1
def name(x):
    for a in range(20):
        if x == M[a]: return 'M%d' % a
        if x == V[a]: return 'V%d' % a
    return '?%d' % st.SZ[x]
def lab(u):
    h, a = st.spine(u)
    if h == S and len(a) == 4 and a[3] == S and a[2] == Y: return 'G %s %s' % (name(a[1]), name(a[0]))
    return '|u|=%d %s' % (st.SZ[u], st.show(u, 90))
for r in (6, 8):
    u = st.app(st.app(G, M[0]), V[r])
    print('start G M0 V%d' % r)
    with D._deep():
        for lev in range(14):
            print('  ', lev, lab(u))
            res = run(st, u, sub)
            if res['stop'] != 'cap': print('   stop', res['stop'], 'head', st.show(res['h'])); break
            it = first_item(res)
            if not it or it[0] != 'ok': print('   no item'); break
            o = settle(st, it[3], sub, dict(runs=0, steps=0))
            if o[0] != 'deeper': print('   settle', o); break
            u = o[1]
