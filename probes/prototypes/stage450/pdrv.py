# lefford: generic GF over set files in parallel; args: OUTDIR W TMAX SET...
import sys, json, time
from poolguard import Pool
import gfgen as G
SP = G.SP
L = [(0,0),(0,1),(1,0),(0,2),(1,2),(2,0),(2,2),(3,0)]
def one(task):
    setn, i, a, b, lab, tmax = task
    t, u = SP.parse(a), SP.parse(b)
    rec = {'set': setn, 'i': i, 'lab': lab, 'tries': []}
    t0 = time.time()
    if t == u:
        rec['r'] = 'equal'
    else:
        E, W = G.watch(t, u)
        rec['W'] = len(W)
        for (h, K) in L:
            r = G.attempt(t, u, h, K, E, W, tmax=tmax)
            rec['tries'].append(('%d.%d' % (h, K), r['r'], r.get('st')))
            if r['r'] in ('SEP', 'CHECKFAIL'):
                rec['r'] = r['r']; rec['st'] = r['st']; rec['tr'] = r['tr']
                c = r['cert']; rec['cert'] = {'sv': c.sv, 'trans': c.trans, 'reach': c.reach, 'q1': c.q1, 'q2': c.q2, 'level': c.level}
                break
        else:
            rec['r'] = 'none'
    rec['sec'] = round(time.time() - t0, 2)
    return rec
if __name__ == '__main__':
    outd, W, tmax = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    tasks = []
    for f in sys.argv[4:]:
        rows = [[x.strip() for x in l.rstrip('\n').split('|')] for l in open(f) if l.strip() and not l.startswith('#')]
        tasks += [(f, i, r[0], r[1], r[2], tmax) for i, r in enumerate(rows)]
    with open(outd + '/gg_all.jsonl', 'a') as fo, Pool(W, mem_cap=int(2.4 * 2**30)) as p:
        for r in p.imap_unordered(one, tasks, chunksize=4):
            fo.write(json.dumps(r) + '\n'); fo.flush()
