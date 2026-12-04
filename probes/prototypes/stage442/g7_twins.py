# g7 part A: twin census.  y ranges over S normal forms of the form S a b (others can't be twins: S v, S a v are nfs)
# with exactly n leaves; key = INF-signature of `y v0` (v0 an inert atom).  Usage: g7_twins.py n start stop out.jsonl
import sys, json, time, resource
import g7_hc as H
H.NF_SIZE = 20000; H.NF_STEPS = 3000; H.HCAP = 3000
def nfs(n, memo={}):
    if n in memo: return memo[n]
    out = []
    if n == 1: out = ['S']
    else:
        for a in nfs(n - 1): out.append('S ' + paren(a))
        for k in range(1, n - 1):
            for a in nfs(k):
                for b in nfs(n - 1 - k): out.append('S ' + paren(a) + ' ' + paren(b))
    memo[n] = out; return out
def paren(s): return s if s == 'S' else '(' + s + ')'
def sab(n):  # nfs of exactly n leaves with two arguments
    return [s for s in nfs(n) if len(H.spine(H.parse(s))) == 2] if False else \
           ['S ' + paren(a) + ' ' + paren(b) for k in range(1, n - 1) for a in nfs(k) for b in nfs(n - 1 - k)]
def sig(t, d):
    """INF approximant signature (necessary condition for INF equality, not a certificate)"""
    n = H.nf(t)
    if n is not None: return 'N' + H.mhash(n)
    if d == 0: return '*'
    h = H.hnf(t)
    if h is not None: return 'H%d:%d(' % (H.head(h), len(H.spine(h))) + ','.join(sig(a, d - 1) for a in H.spine(h)) + ')'
    it = H.permanent_items(t, 120)[:6]
    return 'L%d(' % len(it) + ','.join(sig(a, d - 1) for a in it) + ')'
if __name__ == '__main__':
    n, a, b, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    H.freeze(); ys = sab(n)[a:b]; t0 = time.time(); cnt = {}
    with open(out, 'a') as f:
        for ys_ in ys:
            H.reset()
            try:
                y = H.parse(ys_); t = H.app(y, H.V0)
                nt = H.nf(t)
                if nt is not None: kind, key = 'N', 'N' + H.mhash(nt)
                else:
                    H.NF_SIZE = 400; H.NF_STEPS = 600   # inner nfs: cheaper caps
                    key = sig(t, 2); kind = key[0]
                    H.NF_SIZE = 20000; H.NF_STEPS = 3000
            except H.BudgetExceeded:
                kind, key = 'B', 'B'
                H.NF_SIZE = 20000; H.NF_STEPS = 3000
            cnt[kind] = cnt.get(kind, 0) + 1
            f.write(json.dumps({'n': n, 'y': ys_, 'k': kind, 'key': key}) + '\n')
    print(n, a, b, len(ys), cnt, '%.0fs' % (time.time() - t0), 'maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
