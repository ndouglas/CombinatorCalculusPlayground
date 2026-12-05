src = open('sep.py').read()
src = src.replace('''    SV = ab.leaf(); states.add(SV)
    def val(t):
        if isinstance(t, str): return SV
        p = val(t[0]); q = val(t[1]); r = ab.app(p, q); addT(p, q, r); return r
    q1 = val(t1); q2 = val(t2)
    def fix(''', '''    I = {}; V = []
    def sid(v):
        i = I.get(v)
        if i is None: i = I[v] = len(V); V.append(v)
        return i
    def nat(p, q): return sid(ab.app(V[p], V[q]))
    SV = sid(ab.leaf()); states.add(SV)
    def val(t):
        if isinstance(t, str): return SV
        p = val(t[0]); q = val(t[1]); r = nat(p, q); addT(p, q, r); return r
    q1 = val(t1); q2 = val(t2)
    def fix(''')
src = src.replace('''        if not r1s: addT(qx, qz, ab.app(qx, qz)); r1s = D[(qx, qz)]
        r2s = D.get((qy, qz))
        if not r2s: addT(qy, qz, ab.app(qy, qz)); r2s = D[(qy, qz)]
        for a in r1s:
            for b in r2s:
                if q in D.get((a, b), ()): return
        addT(min(r1s, key=repr), min(r2s, key=repr), q)''', '''        if not r1s: addT(qx, qz, nat(qx, qz)); r1s = D[(qx, qz)]
        r2s = D.get((qy, qz))
        if not r2s: addT(qy, qz, nat(qy, qz)); r2s = D[(qy, qz)]
        for a in r1s:
            for b in r2s:
                if q in D.get((a, b), ()): return
        addT(min(r1s), min(r2s), q)''')
open('sep.py', 'w').write(src)
