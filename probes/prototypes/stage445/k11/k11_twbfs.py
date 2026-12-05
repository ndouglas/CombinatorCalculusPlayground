# whole-peel-tree search (k11_tree.explore, latent prune) on the twin contexts left undecided by the canonical census
# usage: k11_twbfs.py IN.jsonl START COUNT OUT DEPTH NODES
import sys, json, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
TW1 = 'S (S (S S) S) (S S S)'
inp, start, count, outf, dm, nm = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
rows = [json.loads(l) for l in open(inp)]
rows = [r for r in rows if r.get('outcome') == 'budget'][start:start + count]
t0 = time.time()
with open(outf, 'a') as fh:
    for r in rows:
        t = r['ctx'].replace('H', '(' + TW1 + ')')
        t1 = time.time()
        res, sh = KT.explore(t, r['path'], dm, nm, imax=12, store=1_000_000, abbr=False)
        res.update(ctx=r['ctx'], path=r['path'], why=r['why'], levels=r['levels'], sec=round(time.time() - t1, 1))
        res['exposures'] = res['exposures'][:2]
        fh.write(json.dumps(res) + '\n'); fh.flush()
print('done', start, len(rows), 'time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
