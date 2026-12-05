import sys, time
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as SP
Y1 = SP.parse('S (S (S S) S) (S S S)'); Y2 = SP.parse('S (S S (S S S)) (S (S S S) S)')
EY = SP.subterms(Y1, set()) | SP.subterms(Y2, set())
def attempt(t, u, K, E, W, maxst, tmax):
    bud = SP.Budget(v_maxst=maxst, maxtr=400000, maxcf=20_000_000, tmax=tmax)
    try:
        C, sv, q1, q2 = SP._v_complete(t, u, SP._Abs(K, E, W), bud)
    except SP.Cap as e:
        return 'cap', str(e)
    if q1 == q2: return 'same', None
    cert = C.cert(sv, q1, q2, 'K%d' % K)
    if (q1, q2) in set(cert.reach): return 'merged', cert.nstates
    return ('SEP' if SP.check(cert, t, u) else 'CHECKFAIL'), (cert.nstates, len(cert.trans))
rows = [l.rstrip('\n').split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
Ks = [int(x) for x in sys.argv[2].split(',')]
mode = sys.argv[3]
for i, (a, b, lab) in enumerate(rows):
    t, u = SP.parse(a), SP.parse(b)
    E = EY if mode == 'ey' else (SP.subterms(t, set()) | SP.subterms(u, set()))
    res = []
    for K in Ks:
        t0 = time.time()
        r = attempt(t, u, K, E, [Y1, Y2], 20000, 60.0)
        res.append((K, r[0], r[1], round(time.time() - t0, 1)))
        if r[0] == 'SEP': break
    print(i, lab.split()[3], res, flush=True)
