# i9 measures: per-root-step quantities along the pre-exposure part, for candidate decreasing measures.
# usage: python3 i9_meas.py SRC START COUNT STRIDE POSCAP OUT
import sys, json, time, resource
sys.setrecursionlimit(100000)
from i9_lib import Store, positions, replace_at, Y, S, NATOMS
import i9_drive_load as LD
from collections import Counter
src, start, count, stride, poscap, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
N = 3000
INF = 1 << 30

def trace(st, t, yreal):
    UA = st.UA
    h, a = st.spine(t); stk = []; pd = []
    def push(x):
        stk.append(x); i = len(stk) - 1; prev = pd[-1] if pd else -1
        pd.append(prev if prev >= 0 else (i if UA[x] else -1))
    def pop():
        pd.pop(); return stk.pop()
    for x in a: push(x)
    yh, ya = st.spine(yreal)
    steps = []          # (L, deepest-ua index, x, y, z)
    for k in range(N):
        while h == Y:
            for x in ya: push(x)
            h = yh
        if h != S or len(stk) < 3: return steps, 'stop'
        L = len(stk); d = pd[-1]
        x = pop(); y = pop(); z = pop()
        steps.append((L, d, x, y, z))
        push(st.app(y, z)); push(z)
        hx, ax = st.spine(x)
        for arg in ax: push(arg)
        h = hx
    return steps, 'cap'

def main():
    terms = LD.load(src)[start:start + count:stride]
    t0 = time.time()
    agg = Counter(); seqs = []
    with open(out, 'a') as f:
        for tid, s in terms:
            st = Store(); t = st.parse(s)
            memo_d = {}; memo_c = {}
            def uad(u):
                if u == Y: return 0
                if u < NATOMS: return INF
                r = memo_d.get(u)
                if r is None:
                    a, b = st.L[u], st.R[u]
                    r = min((uad(a) if a != Y else INF) + 1, uad(b) + 1); memo_d[u] = r
                return r
            def ucnt(u):
                if u == Y: return 1
                if u < NATOMS: return 0
                r = memo_c.get(u)
                if r is None:
                    a, b = st.L[u], st.R[u]
                    r = (ucnt(a) if a != Y else 0) + ucnt(b); memo_c[u] = r
                return r
            ps = positions(st, t)
            if len(ps) > poscap:
                stp = len(ps) / poscap; ps = [ps[int(i * stp)] for i in range(poscap)]
            for path, sub, depth in ps:
                m = replace_at(st, t, path, Y)
                steps, why = trace(st, m, sub)
                n = len(steps)
                if n < 50: continue
                SM = [INF] * (n + 1)
                for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], steps[k][0])
                # pre-exposure prefix: until deepest ua index < bottom index (an item carries), or absorbed
                rows = []
                for k in range(n - 200):
                    L, d, x, y, z = steps[k]
                    B = SM[k] - 3
                    if d < 0 or d < B: break
                    if L == SM[k]:
                        e = d - B
                        rows.append(dict(k=k, e=e, B=B, psz=st.SZ[x], pd=uad(x), pc=ucnt(x), qd=uad(y), bd=uad(z),
                                         xY=(x == Y), yY=(y == Y)))
                # consecutive e == 2 root steps
                run2 = 0; best2 = 0
                for r in rows:
                    run2 = run2 + 1 if r['e'] == 2 else 0; best2 = max(best2, run2)
                agg['runs'] += 1
                agg['maxconsec_e2_%d' % best2] += 1
                # monotonicity of candidate measures across consecutive e==2 root steps
                e2 = [r for r in rows if r['e'] == 2]
                for key in ('psz', 'pd', 'pc'):
                    for u, v in zip(e2, e2[1:]):
                        if v['k'] == u['k']: continue
                        agg['%s_%s' % (key, 'inc' if v[key] > u[key] else ('dec' if v[key] < u[key] else 'eq'))] += 1
                # e transitions at root steps
                for u, v in zip(rows, rows[1:]):
                    agg['e_%d->%d' % (u['e'], v['e'])] += 1
                    if u['e'] == 2 and v['e'] == 2:
                        agg['e22_gap_%d' % min(v['k'] - u['k'], 5)] += 1
                        agg['e22_psub_%s' % (v['psz'] < u['psz'])] += 1
                for r in rows:
                    if r['e'] == 1 and r['yY']: agg['e1_with_q_eq_Y'] += 1
                    if r['e'] == 2 and r['xY']: agg['e2_with_p_eq_Y'] += 1
                if best2 >= 4 and len(seqs) < 20:
                    seqs.append((tid, path, [(r['k'], r['e'], r['psz'], r['pd'], r['pc']) for r in rows][:12]))
            del st
        f.write(json.dumps(dict(agg=agg, seqs=seqs)) + '\n')
    print('done', src, start, count, 'time %.1f s' % (time.time() - t0), 'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
main()
