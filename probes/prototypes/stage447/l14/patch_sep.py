src = open('sep.py').read()
start = src.index('def complete(')
end = src.index('def reach_pairs(')
new = '''def complete(t1, t2, ab, maxst=3000, maxtr=30000, tmax=120, maxcf=3_000_000):
    """worklist completion: each S-configuration is examined once, when its last transition appears"""
    t0 = time.time()
    D = {}; R = {}; F = {}; states = set(); work = []; ntr = [0]; ncf = [0]
    def addT(p, q, r):
        s = D.setdefault((p, q), set())
        if r in s: return
        s.add(r); R.setdefault(r, set()).add((p, q)); F.setdefault(p, set()).add((q, r))
        states.update((p, q, r)); ntr[0] += 1; work.append((p, q, r))
    SV = ab.leaf(); states.add(SV)
    def val(t):
        if isinstance(t, str): return SV
        p = val(t[0]); q = val(t[1]); r = ab.app(p, q); addT(p, q, r); return r
    q1 = val(t1); q2 = val(t2)
    def fix(qx, qy, qz, q):
        ncf[0] += 1
        r1s = D.get((qx, qz))
        if not r1s: addT(qx, qz, ab.app(qx, qz)); r1s = D[(qx, qz)]
        r2s = D.get((qy, qz))
        if not r2s: addT(qy, qz, ab.app(qy, qz)); r2s = D[(qy, qz)]
        for a in r1s:
            for b in r2s:
                if q in D.get((a, b), ()): return
        addT(min(r1s, key=repr), min(r2s, key=repr), q)
    it = 0
    while work:
        a, b, r = work.pop(); it += 1
        if (it & 255) == 0:
            if len(states) > maxst or ntr[0] > maxtr or ncf[0] > maxcf:
                raise Cap('states %d trans %d configs %d' % (len(states), ntr[0], ncf[0]))
            if time.time() - t0 > tmax: raise Cap('time')
        cfs = []
        if a == SV:                      # bottom: (SV, qx) -> p2
            for (qy, p1) in list(F.get(r, ())):
                for (qz, q) in list(F.get(p1, ())): cfs.append((b, qy, qz, q))
        for (p3, qx) in list(R.get(a, ())):   # middle: (p2, qy) -> p1 with p2 = a
            if p3 != SV: continue
            for (qz, q) in list(F.get(r, ())): cfs.append((qx, b, qz, q))
        for (p2, qy) in list(R.get(a, ())):   # top: (p1, qz) -> q with p1 = a
            for (p3, qx) in list(R.get(p2, ())):
                if p3 == SV: cfs.append((qx, qy, b, r))
        for c in cfs: fix(*c)
    return D, SV, q1, q2, len(states), ntr[0], it

'''
src = src[:start] + new + src[end:]
src = src.replace("""    L = [('K1', 1, E, []), ('K2', 2, E, []), ('K3', 3, E, []),
         ('K1W', 1, E, Wd), ('K2W', 2, E, Wd), ('K3W', 3, E, Wd), ('K4W', 4, E, Wd),""",
"""    L = [('K1', 1, E, []), ('K2', 2, E, []), ('K1W', 1, E, Wd), ('K2W', 2, E, Wd), ('K3', 3, E, []),
         ('K3W', 3, E, Wd), ('K4W', 4, E, Wd),""")
open('sep.py', 'w').write(src)
