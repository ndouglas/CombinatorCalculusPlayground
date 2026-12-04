# typeSep census: python3 e5_census.py START END OUT  (rows of e5_ys.jsonl with START <= i < END)
import sys, json, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
from d4_inv import *
import stage435_wbase as Wb
K = 4
a, b, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rows = [json.loads(l) for l in open('e5_ys.jsonl')][a:b]
T0 = time.time()
with open(outp, 'w') as f:
    for r in rows:
        t0 = time.time()
        ry, lsym = C.sym_round(r['y'])
        res = dict(r)
        res['sep'] = None; res['pos'] = None
        for k in range(K + 1):
            try:
                p = separate(r['y'], lsym, k)
            except RecursionError:
                p = 'rec'
            if isinstance(p, int):
                res['sep'], res['pos'] = k, p
                break
        if r['c437'] is None:
            c = Wb.certify1(r['y'])
            res['route'] = c['route'] or 'layers'
        else:
            res['route'] = r['c437']
        res['sec'] = round(time.time() - t0, 3)
        f.write(json.dumps(res) + '\n')
print('chunk', a, b, 'wall', round(time.time() - T0, 1), 's peakMB', round(peak_mb()))
