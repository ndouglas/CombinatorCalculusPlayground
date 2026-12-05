# Genet-style completion with position-named fresh states (ancestor approximation):
# initial states = exact subterms of t1, t2; a contractum x z (y z) -> q gets states name(q,'L') for x z and
# name(q,'R') for y z; name(q, s) = (base(q), suffix of path+s of length <= h).  Finite, so it terminates.
import time
from sep import A, parse, show, subterms, Cap, reach_pairs, check, runs
def gcomplete(t1, t2, h, maxst=4000, maxtr=40000, tmax=30, maxcf=1_000_000, reuse=False):
    t0 = time.time()
    I = {}; V = []
    def sid(v):
        i = I.get(v)
        if i is None: i = I[v] = len(V); V.append(v)
        return i
    D = {}; R = {}; F = {}; work = []; ntr = [0]; ncf = [0]
    def addT(p, q, r):
        s = D.setdefault((p, q), set())
        if r in s: return
        s.add(r); R.setdefault(r, set()).add((p, q)); F.setdefault(p, set()).add((q, r)); ntr[0] += 1
        work.append((p, q, r))
    SV = sid(('i', 'S'))
    def val(t):
        if isinstance(t, str): return SV
        p = val(t[0]); q = val(t[1]); r = sid(('i', t)); addT(p, q, r); return r
    q1 = val(t1); q2 = val(t2)
    def name(q, s):
        v = V[q]
        if v[0] == 'i': return sid(('n', q, s))
        return sid(('n', v[1], (v[2] + s)[-h:] if h > 0 else ''))
    def fix(qx, qy, qz, q):
        ncf[0] += 1
        r1s = D.get((qx, qz), ()); r2s = D.get((qy, qz), ())
        for a in r1s:
            for b in r2s:
                if q in D.get((a, b), ()): return
        if reuse and r1s: n1 = min(r1s)
        else: n1 = name(q, 'L'); addT(qx, qz, n1)
        if reuse and r2s: n2 = min(r2s)
        else: n2 = name(q, 'R'); addT(qy, qz, n2)
        addT(n1, n2, q)
    it = 0
    while work:
        a, b, r = work.pop(); it += 1
        if (it & 255) == 0:
            if len(V) > maxst or ntr[0] > maxtr or ncf[0] > maxcf: raise Cap('states %d trans %d configs %d' % (len(V), ntr[0], ncf[0]))
            if time.time() - t0 > tmax: raise Cap('time')
        cfs = []
        if a == SV:
            for (qy, p1) in list(F.get(r, ())):
                for (qz, q) in list(F.get(p1, ())): cfs.append((b, qy, qz, q))
        for (p3, qx) in list(R.get(a, ())):
            if p3 != SV: continue
            for (qz, q) in list(F.get(r, ())): cfs.append((qx, b, qz, q))
        for (p2, qy) in list(R.get(a, ())):
            for (p3, qx) in list(R.get(p2, ())):
                if p3 == SV: cfs.append((qx, qy, b, r))
        for c in cfs: fix(*c)
    return D, SV, q1, q2, len(V), ntr[0], it
def gladder(t1, t2, hs=(0, 1, 2, 3, 4, 5, 6), tmax=20):
    log = []
    for h in hs:
        for reuse in (False,):
            try:
                D, SV, q1, q2, ns, nt, it = gcomplete(t1, t2, h, tmax=tmax, reuse=reuse)
                if (q1, q2) in reach_pairs(D, SV): log.append((f'G{h}', 'merged', ns, nt)); continue
            except Cap as e:
                log.append((f'G{h}', 'cap:' + str(e))); continue
            ck = check(D, SV, q1, q2, t1, t2)
            log.append((f'G{h}', 'SEPARATED', ns, nt, ck))
            return ('SEP' if ck == 'OK' else 'BUG:' + ck), f'G{h}', log
    return 'FAIL', None, log
if __name__ == '__main__':
    import sys
    lines = [l for l in open(sys.argv[1]) if l.strip()][int(sys.argv[2]):int(sys.argv[3])]
    for idx, l in enumerate(lines):
        a, b, lab = [x.strip() for x in l.split('|')]
        t1, t2 = parse(a), parse(b); t0 = time.time()
        v, lev, log = gladder(t1, t2)
        print(int(sys.argv[2]) + idx, lab, v, lev, [x[1][:9] + ('/' + str(x[2]) + '/' + str(x[3]) if len(x) > 2 else '') for x in log], f'{time.time()-t0:.1f}s', flush=True)
