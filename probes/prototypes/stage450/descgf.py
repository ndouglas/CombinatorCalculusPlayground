# DESC-GF: DESC-G0 (stage449_desc) with the leaf separator G0 replaced by "G0, else generic GF ladder" (scratch)
import sys, json, time, os
sys.path.insert(0, os.environ.get('CCP_PROBES', '/Users/nathan/Projects/CombinatorCalculusPlayground/probes'))
import stage449_desc as D
import gfgen as G
P = D.P
L = [(0,0),(0,1),(1,0),(0,2),(1,2),(2,0),(2,2),(3,0)]
_orig = D._Search.g0
def g0gf(self, a, b):
    key = ('gf', a, b)
    r = self.g0_memo.get(key)
    if r is None:
        c, why = _orig(self, a, b)
        if c is None and a != b:
            E, W = G.watch(a, b)
            for (h, K) in L:
                x = G.attempt(a, b, h, K, E, W, maxst=8000, tmax=10)
                if x['r'] == 'SEP':
                    c = x['cert']; break
        r = self.g0_memo[key] = (c, why)
    return r
D._Search.g0 = g0gf

def one(task):
    setn, i, a, b, lab, B = task
    t, u = P.parse(a), P.parse(b)
    t0 = time.time()
    res = D.desc_g0(t, u, D.bounds_for(B))
    rec = {'set': setn, 'i': i, 'lab': lab, 'v': res.verdict, 'hit': list(res.bounds_hit), 'sec': round(time.time() - t0, 1)}
    if res.verdict == 'separated':
        cert = res.cert.root()
        try:
            ok = P.check(cert, t, u)
        except Exception as e:
            ok = 'ERR %r' % e
        rec['check'] = ok
        rec['st'] = cert.nstates
        rec['level'] = cert.level; rec['leaf'] = res.stats.get('leaf_kind'); rec['depth'] = res.stats.get('leaf_depth')
    return rec

if __name__ == '__main__':
    from poolguard import Pool
    outf, W, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    tasks = []
    for spec in sys.argv[4:]:
        f, _, idxs = spec.partition(':')
        rows = [[x.strip() for x in l.rstrip('\n').split('|')] for l in open(f) if l.strip() and not l.startswith('#')]
        keep = set(int(x) for x in idxs.split(',')) if idxs else None
        tasks += [(f, i, r[0], r[1], r[2], B) for i, r in enumerate(rows) if keep is None or i in keep]
    with open(outf, 'a') as fo, Pool(W, mem_cap=int(2.4 * 2**30)) as p:
        for r in p.imap_unordered(one, tasks):
            fo.write(json.dumps(r) + '\n'); fo.flush()
