# o17 driver: value-abstraction completion (stage447_sep._Abs) on original pairs; tasks from a TSV
import sys, time, json
import stage447_sep as SP
from poolguard import Pool
Y1 = SP.parse('S (S (S S) S) (S S S)'); Y2 = SP.parse('S (S S (S S S)) (S (S S S) S)')
EY = SP.subterms(Y1, set()) | SP.subterms(Y2, set())

def one(task):
    tag, a, b, K, mode, tmax, maxst = task
    t, u = SP.parse(a), SP.parse(b)
    E = EY if mode == 'ey' else (SP.subterms(t, set()) | SP.subterms(u, set()))
    W = [Y1, Y2] if mode != 'nw' else []
    bud = SP.Budget(v_maxst=maxst, maxtr=20 * maxst * 10, maxcf=10**9, tmax=tmax)
    t0 = time.time()
    out = {'tag': tag, 'K': K, 'mode': mode}
    try:
        C, sv, q1, q2 = SP._v_complete(t, u, SP._Abs(K, E, W), bud)
        if q1 == q2:
            out['r'] = 'same'
        else:
            cert = C.cert(sv, q1, q2, 'K%d%s' % (K, mode))
            if (q1, q2) in set(cert.reach):
                out['r'] = 'merged'; out['st'] = cert.nstates
            else:
                ok = SP.check(cert, t, u)
                out['r'] = 'SEP' if ok else 'CHECKFAIL'
                out['st'] = cert.nstates; out['tr'] = len(cert.trans)
                out['cert'] = cert._asdict()
    except SP.Cap as e:
        out['r'] = 'cap'; out['why'] = str(e)
    out['sec'] = round(time.time() - t0, 1)
    return out

if __name__ == '__main__':
    tasks = []
    for l in open(sys.argv[1]):
        f = l.rstrip('\n').split('\t')
        tasks.append((f[0], f[1], f[2], int(f[3]), f[4], float(f[5]), int(f[6])))
    W = int(sys.argv[3])
    with open(sys.argv[2], 'a') as fo, Pool(W, mem_cap=int(2.4 * 2**30)) as p:
        for r in p.imap_unordered(one, tasks):
            fo.write(json.dumps(r) + '\n'); fo.flush()
