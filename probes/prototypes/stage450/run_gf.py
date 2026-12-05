# run the GF ladder on a set file; JSONL with certificates; args: SET OUT COMBOS TMAX [LO HI]
import sys, json, time
from gf import *
rows = [l.rstrip('\n').split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
combos = [tuple(int(x) for x in c.split('.')) for c in sys.argv[3].split(',')]
tmax = float(sys.argv[4])
lo = int(sys.argv[5]) if len(sys.argv) > 5 else 0
hi = int(sys.argv[6]) if len(sys.argv) > 6 else len(rows)
with open(sys.argv[2], 'a') as fo:
    for i in range(lo, min(hi, len(rows))):
        a, b, lab = rows[i]
        t, u = SP.parse(a), SP.parse(b)
        rec = {'i': i, 'lab': lab, 'tries': []}
        t0 = time.time()
        if t == u:
            rec['r'] = 'equal'
        else:
            for (h, K) in combos:
                r = attempt(t, u, h, K, EY, [Y1, Y2], tmax=tmax)
                rec['tries'].append(('%d.%d' % (h, K), r['r'], r.get('st')))
                if r['r'] in ('SEP', 'CHECKFAIL'):
                    rec['r'] = r['r']; rec['st'] = r['st']; rec['tr'] = r['tr']
                    c = r['cert']; rec['cert'] = {'sv': c.sv, 'trans': c.trans, 'reach': c.reach, 'q1': c.q1, 'q2': c.q2, 'level': c.level}
                    break
            else:
                rec['r'] = 'none'
        rec['sec'] = round(time.time() - t0, 2)
        fo.write(json.dumps(rec) + '\n'); fo.flush()
