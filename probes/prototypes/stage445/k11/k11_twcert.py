# certification (k11_cert, depth D) on the twin contexts left undecided by the canonical census
import sys, json, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
from k11_cert import Cert
TW1 = 'S (S (S S) S) (S S S)'
inp, outf, depth = sys.argv[1], sys.argv[2], int(sys.argv[3])
rows = [json.loads(l) for l in open(inp)]
rows = [r for r in rows if r.get('outcome') == 'budget']
t0 = time.time()
with open(outf, 'w') as fh:
    for r in rows:
        st = Store(1_000_000)
        with D._deep():
            term = st.parse(r['ctx'].replace('H', '(' + TW1 + ')')); sub = at(st, term, r['path'])
            root = replace_at(st, term, r['path'], Y)
            C = Cert(st, sub)
            try: ok = C.cert(root, depth)
            except Budget: ok = 'store'
        fh.write(json.dumps(dict(ctx=r['ctx'], path=r['path'], why=r['why'], cert=ok)) + '\n')
        del st, C
print('done', len(rows), 'time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
