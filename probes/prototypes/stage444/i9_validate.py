# validate the stack machine against g7_hc.head_step on the REAL terms (Y substituted back), first 60 steps
import sys
sys.setrecursionlimit(100000)
import g7_hc as H
from i9_lib import Store, positions, replace_at, Y, S, NATOMS
import i9_lib
SP = ''
terms = [l.split('\t')[2].strip() for l in open('h8_nohnf11.tsv')][::200]
bad = 0; tot = 0
for s in terms:
    st = Store(); t = st.parse(s)
    for path, sub, depth in positions(st, t)[:4]:
        m = replace_at(st, t, path, Y)
        # instrumented copy of run that yields the full term each step
        h, a = st.spine(m); stk = list(a)
        def real(h, stk):
            # rebuild with Y -> sub
            def rs(u):
                if u == Y: return st.show(sub, 10**6)
                return st.show(u, 10**6)
            def sub_all(u, memo={}):
                if u == Y: return sub
                if u < NATOMS: return u
                return st.app(sub_all(st.L[u]), sub_all(st.R[u]))
            u = sub if h == Y else h
            for x in reversed(stk): u = st.app(u, sub_all(x))
            return st.show(u, 10**6)
        u = H.parse(s); hs = []
        for k in range(60):
            hs.append(H.show(u, 10**6)); u = H.head_step(u)
            if u is None: break
        mine = []
        for k in range(60):
            if h == Y:
                hy, ay = st.spine(sub)
                stk.extend(ay); h = hy
            mine.append(real(h, stk))
            if len(stk) < 3: break
            x = stk.pop(); y = stk.pop(); z = stk.pop()
            stk.append(st.app(y, z)); stk.append(z)
            hx, ax = st.spine(x); stk.extend(ax); h = hx
        tot += 1
        if mine != hs[:len(mine)]: bad += 1; print('MISMATCH', s, path)
print('validated', tot, 'bad', bad)
