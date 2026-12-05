import sys, random, collections
from gf import *
rows = [l.rstrip('\n').split(' | ') for l in open('ex32b.txt')]
random.seed(5)
def unapplied(t, Y):
    # occurrences of Y not in function position
    cnt = 0; st = [(t, False)]
    while st:
        v, isfun = st.pop()
        if v == Y and not isfun: cnt += 1
        if v != S and v != Y:
            st.append((v[0], True)); st.append((v[1], False))
        elif v == Y:
            pass
    return cnt
def redexes(t, path=''):
    out = []; st = [(t, '')]
    while st:
        v, p = st.pop()
        if v == S: continue
        if SP.is_redex(v): out.append(p)
        st.append((v[0], p + 'L')); st.append((v[1], p + 'R'))
    return out
summary = collections.Counter()
for i in range(len(rows)):
    t, u = SP.parse(rows[i][0]), SP.parse(rows[i][1])
    best = None
    for (h, K) in [(0,0),(0,1),(1,0),(0,2)]:
        bud = SP.Budget(v_maxst=20000, maxtr=800000, maxcf=10**9, tmax=30)
        C, sv, q1, q2 = gf_complete(t, u, h, SP._Abs(K, EY, [Y1, Y2]), bud)
        reach = C.common_pairs(sv)
        if (q1, q2) not in reach: best = (h, K, C, sv, q1, q2, reach); break
    h, K, C, sv, q1, q2, reach = best
    fl = collections.Counter(C.V[q][1][2] for q in range(len(C.V)))
    mixed = sum(1 for (a, b) in reach if {C.V[a][1][2], C.V[b][1][2]} == {1, 2})
    both = fl.get(3, 0)
    row = {}
    for (a, b, r) in C.cert(sv, q1, q2, '').trans: row.setdefault(a, []).append((b, r))
    # random reduct sampling
    minU = 10**9; inq = 0; n = 0
    for side, x0, Y, q in ((1, t, Y1, q1), (2, u, Y2, q2)):
        for w in range(40):
            x = x0
            for s in range(60):
                rs = redexes(x)
                if not rs or SP.size(x) > 3000: break
                x = SP.step_at(x, random.choice(rs))
                n += 1
                minU = min(minU, unapplied(x, Y))
                if q in SP._ck_runs(sv, row, x, {}): inq += 1
    print(i, 'h.K=%d.%d' % (h, K), 'states', len(C.V), 'flags', dict(fl), 'q1/q2 flags', C.V[q1][1][2], C.V[q2][1][2],
          'reach', len(reach), 'mixed(1,2)', mixed, '| sampled reducts', n, 'min unapplied own twin', minU, 'in own q', inq, flush=True)
