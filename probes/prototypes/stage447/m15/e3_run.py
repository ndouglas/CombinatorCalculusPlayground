# E3: INF-equal-style variants of candidate 1: G0-G2 direct; else C33' reducts (LO k = 4, 8, 16) with G0-G1;
# else value ladder (K2W, K3Wall); else bounded join search.  JSONL out.
import sys, json
from lib import *
from sep import ladder, reducts
sys.path.insert(0, '../l14')
def lo(t, k):
    for _ in range(k):
        u = lo_step(t)
        if u is None: break
        t = u
    return t
def joinsearch(t1, t2, maxsize=80, maxn=600):
    if t1 == t2: return True
    seen = [{t1}, {t2}]; fr = [[t1], [t2]]
    while fr[0] or fr[1]:
        for s in (0, 1):
            nf = []
            for u in fr[s]:
                for v in reducts(u):
                    if v in seen[s] or size(v) > maxsize: continue
                    if v in seen[1 - s]: return True
                    seen[s].add(v); nf.append(v)
                    if len(seen[s]) > maxn: return None
            fr[s] = nf
    return None
out = open(sys.argv[2], 'w')
for line in open(sys.argv[1]):
    a, b, lab = [x.strip() for x in line.split('|')]
    sep._tab.clear(); t1, t2 = parse(a), parse(b); t0 = time.time()
    rec = {'label': lab}
    v, lev, log = gladder(t1, t2, hs=(0, 1, 2), tmax=5)
    if v == 'SEP':
        rec.update(v='SEP', how=lev, st=[x for x in log if x[0] == lev][0][2])
    else:
        for k in (4, 8, 16):
            u1, u2 = lo(t1, k), lo(t2, k)
            v, lev, log = gladder(u1, u2, hs=(0, 1), tmax=5)
            if v == 'SEP':
                rec.update(v='SEP', how=f'reducts k={k} {lev}', st=[x for x in log if x[0] == lev][0][2]); break
        else:
            v, lev, log = ladder(t1, t2, maxst=3000, tmax=5, levels=['K2W', 'K3Wall'])
            if v == 'SEP':
                rec.update(v='SEP', how=lev, st=[x for x in log if x[0] == lev][0][2])
            else:
                rec.update(v='FAIL', join=joinsearch(t1, t2))
    rec['sec'] = round(time.time() - t0, 1)
    out.write(json.dumps(rec) + '\n'); out.flush()
