# symbolic check of the 1472 transition (a): S P N_j N_m -> S P N_{j-1} N_m with N_j = F^j v0, N_m = F^m v1 opaque
from j10_lib import *
st = Store(); sub = S
A = st.parse('S S S'); P = st.app(S, A)
def F(x): return st.app(st.app(S, P), x)
def tw(a, base):
    for _ in range(a): base = F(base)
    return base
for j, m in ((3, 6), (5, 9)):
    # plant a Y somewhere so that items carry: N_m's base is S Y A P (=Z) -- keep v0 opaque at the j side
    Z = st.app(st.app(st.app(S, Y), A), P)
    u = st.app(st.app(st.app(S, P), tw(j, 1)), tw(m, Z))   # v0 = atom 1
    with D._deep():
        for lev in range(j + 2):
            h, a = st.spine(u)
            lab = [x for x in range(12) if a and len(a) == 2 and a[1] == tw(x, 1)]
            print((j, m), lev, 'S P N_%s N_m' % lab if lab else st.show(u, 80))
            res = run(st, u, sub)
            if res['stop'] != 'cap': print('  stop', res['stop'], st.show(res['h'])); break
            it = first_item(res)
            o = settle(st, it[3], sub, dict(runs=0, steps=0))
            if o[0] != 'deeper': print('  settle', o); break
            u = o[1]
