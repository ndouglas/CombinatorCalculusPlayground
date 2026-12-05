# ablations on lefford: plain G_h (h<=3) and GF without flags (W=[], tags from the generic watch set), original pair
import sys, json, time
from poolguard import Pool
import gfgen as G
SP = G.SP
L = [(0,0),(0,1),(1,0),(0,2),(1,2),(2,0),(2,2),(3,0)]
def one(task):
    setn, i, a, b, lab = task
    t, u = SP.parse(a), SP.parse(b)
    out = {'set': setn, 'i': i}
    bud = SP.Budget(g_maxst=20000, maxtr=800000, maxcf=10**9, tmax=10)
    g = None
    for h in range(4):
        try:
            C, sv, q1, q2 = SP._g_complete(t, u, h, bud)
        except SP.Cap:
            continue
        if q1 != q2:
            ce = C.cert(sv, q1, q2, 'G')
            if (q1, q2) not in set(ce.reach) and SP.check(ce, t, u): g = h; break
    out['G'] = g
    E, W = G.watch(t, u)
    nf = None
    for (h, K) in L:
        if G.attempt(t, u, h, K, E, [], tmax=10)['r'] == 'SEP': nf = '%d.%d' % (h, K); break
    out['GFnoflag'] = nf
    return out
if __name__ == '__main__':
    tasks = []
    for f in sys.argv[3:]:
        rows = [[x.strip() for x in l.rstrip('\n').split('|')] for l in open(f) if l.strip() and not l.startswith('#')]
        tasks += [(f, i, r[0], r[1], r[2]) for i, r in enumerate(rows)]
    with open(sys.argv[1], 'a') as fo, Pool(int(sys.argv[2]), mem_cap=int(2.4 * 2**30)) as p:
        for r in p.imap_unordered(one, tasks):
            fo.write(json.dumps(r) + '\n'); fo.flush()
