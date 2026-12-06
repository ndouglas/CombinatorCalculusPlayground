# Q19 scratch driver: desc_gf_join_dovetail(t, u, R) per row; JSONL records; certificates re-checked.
# usage: run.py SET OUT R [W]   (W > 1: poolguard.Pool with W <= 32 workers; W = 1: in-process)
import json, os, sys, time
sys.path.insert(0, os.environ.get('PROBES') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
import stage447_sep as P, stage449_desc as D, stage451_join as J

def task(job):
    i, a, b, lab, R = job
    t, u = P.parse(a), P.parse(b)
    nh = [P.head_normalise(x, 300, 200000)[0] is None for x in (t, u)]
    t0 = time.time()
    r = J.desc_gf_join_dovetail(t, u, R)
    rec = {'i': i, 'label': lab, 'size': [P.size(t), P.size(u)], 'nohnf300': nh, 'verdict': r.label(),
           'round': r.stats.get('round'), 'phase': r.stats.get('phase'), 'bounds_hit': list(r.bounds_hit),
           'join': r.stats.get('join'), 'sec': round(time.time() - t0, 2)}
    if r.cert is not None:
        rec['checked'] = D.recheck(r.cert.to_json(), t, u)
        rec['cert'] = r.cert.to_json()
        if r.cert.leaf:
            rec['leaf_kind'] = r.cert.leaf.get('kind'); rec['leaf_level'] = r.cert.leaf.get('level')
            rec['states'] = r.cert.leaf.get('nstates'); rec['path_len'] = len(r.cert.path)
    return rec

def main(setp, outp, R, W=1):
    rows = P.read_set(setp)
    jobs = [(i, a, b, lab, int(R)) for i, (a, b, lab) in enumerate(rows)]
    recs = []
    if int(W) <= 1:
        it = map(task, jobs)
        for rec in it:
            print(rec['i'], rec['label'], rec['verdict'], rec['phase'], rec['round'], rec['sec'], flush=True)
            recs.append(rec)
    else:
        from poolguard import Pool
        with Pool(min(int(W), 32), mem_cap=int(2.5 * 2**30)) as p:
            pend = [(j, p.apply_async(task, (j,))) for j in jobs]
            for j, ar in pend:
                try:
                    rec = ar.get()
                except MemoryError:
                    rec = {'i': j[0], 'label': j[3], 'verdict': 'undecided(memory)'}
                print(rec['i'], rec['label'], rec['verdict'], rec.get('phase'), rec.get('round'), rec.get('sec'), flush=True)
                recs.append(rec)
    with open(outp, 'w') as f:
        for rec in sorted(recs, key=lambda r: r['i']):
            f.write(json.dumps(rec, sort_keys=True) + '\n')

if __name__ == '__main__':
    main(*sys.argv[1:])
