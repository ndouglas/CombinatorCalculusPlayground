import sys, collections
from gf import *
rows = [l.rstrip('\n').split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
lo, hi = int(sys.argv[2]), int(sys.argv[3])
cnt = collections.Counter()
for i in range(lo, min(hi, len(rows))):
    a, b, lab = rows[i]
    t, u = SP.parse(a), SP.parse(b)
    bud = SP.Budget(g_maxst=20000, maxtr=400000, maxcf=10**8, tmax=10)
    res = []
    for h in range(7):
        try:
            C, sv, q1, q2 = SP._g_complete(t, u, h, bud)
        except SP.Cap as e:
            res.append('cap'); continue
        if q1 == q2: res.append('same'); continue
        ce = C.cert(sv, q1, q2, 'G')
        if (q1, q2) in set(ce.reach): res.append('m%d' % ce.nstates); continue
        res.append('SEP%d' % ce.nstates if SP.check(ce, t, u) else 'FAIL'); break
    cnt[res[-1][:3]] += 1
    print(i, lab.split()[3] if len(lab.split()) > 3 else lab, res, flush=True)
print(cnt)
