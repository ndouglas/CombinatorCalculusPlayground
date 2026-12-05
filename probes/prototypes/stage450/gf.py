# G_h x value-abstraction product completion ("GF"): state = (origin name as in G_h, _Abs value)
import sys, time
import os; sys.path.insert(0, os.environ.get('CCP_PROBES', '/Users/nathan/Projects/CombinatorCalculusPlayground/probes'))
import stage447_sep as SP
S = SP.S
Y1 = SP.parse('S (S (S S) S) (S S S)'); Y2 = SP.parse('S (S S (S S S)) (S (S S S) S)')
EY = SP.subterms(Y1, set()) | SP.subterms(Y2, set())

def gf_complete(t1, t2, h, ab, bud):
    C = SP._Completion(bud.v_maxst, bud.maxtr, bud.maxcf, bud.tmax)
    sv = C.sid((('i', S), ab.leaf()))
    memo = {}
    def val(t):
        if t == S: return sv
        r = memo.get(t)
        if r is None:
            p, q = val(t[0]), val(t[1])
            r = memo[t] = C.sid((('i', t), ab.app(C.V[p][1], C.V[q][1])))
            C.add(p, q, r)
        return r
    q1, q2 = val(t1), val(t2)
    def name(q, s, av):
        g = C.V[q][0]
        if g[0] == 'i':
            return C.sid((('n', q, s), av))
        return C.sid((('n', g[1], (g[2] + s)[-h:] if h > 0 else ''), av))
    def fix(qx, qy, qz, q):
        n1 = name(q, 'L', ab.app(C.V[qx][1], C.V[qz][1]))
        n2 = name(q, 'R', ab.app(C.V[qy][1], C.V[qz][1]))
        C.add(qx, qz, n1); C.add(qy, qz, n2); C.add(n1, n2, q)
    C.run(sv, fix)
    return C, sv, q1, q2

def attempt(t, u, h, K, E, W, maxst=20000, tmax=60.0, kind='gf'):
    bud = SP.Budget(v_maxst=maxst, maxtr=40 * maxst, maxcf=10**9, tmax=tmax)
    try:
        if kind == 'gf':
            C, sv, q1, q2 = gf_complete(t, u, h, SP._Abs(K, E, W), bud)
        else:
            C, sv, q1, q2 = SP._v_complete(t, u, SP._Abs(K, E, W), bud)
    except SP.Cap as e:
        return {'r': 'cap', 'why': str(e)}
    if q1 == q2: return {'r': 'same'}
    cert = C.cert(sv, q1, q2, '%s%d.%d' % (kind, h, K))
    if (q1, q2) in set(cert.reach): return {'r': 'merged', 'st': cert.nstates}
    ok = SP.check(cert, t, u)
    return {'r': 'SEP' if ok else 'CHECKFAIL', 'st': cert.nstates, 'tr': len(cert.trans), 'cert': cert}

if __name__ == '__main__':
    rows = [l.rstrip('\n').split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    combos = [tuple(int(x) for x in c.split('.')) for c in sys.argv[4].split(',')]
    tmax = float(sys.argv[5])
    for i in range(lo, min(hi, len(rows))):
        t, u = SP.parse(rows[i][0]), SP.parse(rows[i][1])
        res = []
        for (h, K) in combos:
            t0 = time.time()
            r = attempt(t, u, h, K, EY, [Y1, Y2], tmax=tmax)
            res.append(('%d.%d' % (h, K), r['r'], r.get('st'), r.get('tr'), round(time.time() - t0, 1)))
            if r['r'] == 'SEP': break
        print(i, rows[i][2].split()[3], res, flush=True)
