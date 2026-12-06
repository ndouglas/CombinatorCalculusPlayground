# Q19 scratch: GF on the ORIGINAL pair at single rungs (0, K), K = 0..KMAX (stage450_gf.bounds_for(B) caps); the first
# separating K, its certificate re-checked by stage447_sep.check. Diagnostic of "would a longer GF ladder separate".
# usage: kscan.py SET OUT KMAX B W
import json, os, sys, time
sys.path.insert(0, os.environ.get('PROBES') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
import stage447_sep as P, stage450_gf as G

def task(job):
    i, a, b, lab, kmax, B = job
    t, u = P.parse(a), P.parse(b)
    bd = G.bounds_for(B)._replace(gf_rungs=1)
    hist = []
    rec = {'i': i, 'label': lab, 'size': [P.size(t), P.size(u)], 'sepK': None}
    for K in range(kmax + 1):
        t0 = time.time()
        g = G.gf_separate(t, u, None, bd, [(0, K)])
        hist.append([K, g.verdict, list(g.bounds_hit), round(time.time() - t0, 2)])
        if g.verdict == 'separated':
            rec.update(sepK=K, states=g.cert.nstates, checked=P.check(g.cert, t, u))
            break
    rec['hist'] = hist
    return rec

def main(setp, outp, kmax, B, W):
    rows = P.read_set(setp)
    jobs = [(i, a, b, lab, int(kmax), int(B)) for i, (a, b, lab) in enumerate(rows)]
    from poolguard import Pool
    recs = []
    with Pool(min(int(W), 32), mem_cap=int(3 * 2**30)) as p:
        for j, ar in [(j, p.apply_async(task, (j,))) for j in jobs]:
            try:
                rec = ar.get()
            except MemoryError:
                rec = {'i': j[0], 'label': j[3], 'sepK': 'memory'}
            print(rec['i'], rec['label'], rec['sepK'], rec.get('states'), flush=True)
            recs.append(rec)
    with open(outp, 'w') as f:
        for rec in recs:
            f.write(json.dumps(rec, sort_keys=True) + '\n')

if __name__ == '__main__':
    main(*sys.argv[1:])
