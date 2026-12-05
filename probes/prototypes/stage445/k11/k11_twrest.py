# the twin contexts neither certified (k11_cert depth 4) nor exposed by the BFS: random walks (k11_walk) + deeper cert
import sys, json, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
from k11_cert import Cert
import k11_walk
TW1 = 'S (S (S S) S) (S S S)'
rows = [json.loads(l) for l in open('twbfs2.jsonl')]
rows = [r for r in rows if r['n_exp'] == 0]
start, count, outf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
t0 = time.time()
with open(outf, 'a') as fh:
    for r in rows[start:start + count]:
        t = r['ctx'].replace('H', '(' + TW1 + ')')
        ends, exps, dep = k11_walk.walks(t, r['path'], 300, 40, 7)
        st = Store(1_500_000)
        with D._deep():
            term = st.parse(t); sub = at(st, term, r['path']); root = replace_at(st, term, r['path'], Y)
            try: c = Cert(st, sub, nsteps=3000, cands=8).cert(root, 8)
            except Budget: c = 'store'
        del st
        fh.write(json.dumps(dict(ctx=r['ctx'], path=r['path'], ends=dict(ends), exp=exps[:2], cert8=c)) + '\n'); fh.flush()
print('done', start, count, 'time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
