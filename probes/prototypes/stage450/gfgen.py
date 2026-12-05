# generic GF: watched set W = the NF pairs on the top difference frontier of (t, u); E = subterms of W
import sys, json, time
from gf import *

def branch(t, u, out):
    """differing positions where both sides are NFs and the difference branches (both children differ, or a child
    pair is S-vs-application): the minimal 'difference atoms'"""
    if t == u or t == S or u == S: return
    d0, d1 = t[0] != u[0], t[1] != u[1]
    sv = any((x == S) != (y == S) for x, y in ((t[0], u[0]), (t[1], u[1])))
    if SP.is_nf(t) and SP.is_nf(u) and ((d0 and d1) or sv):
        out.append((t, u))
    branch(t[0], u[0], out); branch(t[1], u[1], out)

def watch(t, u, cap=8):
    fr = []
    branch(t, u, fr)
    W = []
    for a, b in fr:
        for v in (a, b):
            if v != S and v not in W: W.append(v)
    if not W:
        W = SP._ordered_nfs(SP.subterms(t, set()) ^ SP.subterms(u, set()))[:6]
    W = sorted(W, key=lambda v: (-SP.size(v), SP.show(v)))[:cap]
    E = set()
    for w in W: SP.subterms(w, E)
    return E, W

if __name__ == '__main__':
    rows = [l.rstrip('\n').split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
    rows = [[x.strip() for x in r] for r in rows]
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
                E, W = watch(t, u)
                rec['W'] = [SP.show(w) for w in W]
                for (h, K) in combos:
                    r = attempt(t, u, h, K, E, W, tmax=tmax)
                    rec['tries'].append(('%d.%d' % (h, K), r['r'], r.get('st')))
                    if r['r'] in ('SEP', 'CHECKFAIL'):
                        rec['r'] = r['r']; rec['st'] = r['st']; rec['tr'] = r['tr']
                        c = r['cert']; rec['cert'] = {'sv': c.sv, 'trans': c.trans, 'reach': c.reach, 'q1': c.q1, 'q2': c.q2, 'level': c.level}
                        break
                else:
                    rec['r'] = 'none'
            rec['sec'] = round(time.time() - t0, 2)
            fo.write(json.dumps(rec) + '\n'); fo.flush()
