# Stage 423: the wrapper prediction. The 11-leaf lazy-periodic family is S (S X) (S (S S)) (S S) with period 3, the
# 12-leaf one S (S (S X)) (S (S S)) (S S) with period 4. Build S (S^k X) (S (S S)) (S S) for k = 1..4 and X over all
# S-terms with <= XMAX leaves; report coarse periods (INF_3 keys, K head steps) and lazy survivors at the budget.
import os, sys, time
os.environ.setdefault('HC_NODE_BUDGET', '60000000')
from poolguard import Pool
import stage416_hc as H
from stage416_verify import coarse_periods
KMAX = int(sys.argv[1]); XMAX = int(sys.argv[2]); W = int(sys.argv[3]); KS = int(sys.argv[4]) if len(sys.argv) > 4 else 300
BUD = int(sys.argv[5]) if len(sys.argv) > 5 else 2000
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def build(k, x):
    a = x
    for _ in range(k): a = H.app(H.S, a)
    ss = H.app(H.S, H.S); return H.app(H.app(H.app(H.S, a), H.app(H.S, ss)), ss)
def check(args):
    k, x = args
    try:
        H.reset(); t = build(k, x)
        if H.nf(t) is not None or H.hnf(t) is not None: return (k, x, 'not no-hnf', None, None)
        items = H.permanent_items(t, KS); n = len(items)
        keys = [H.INF(c, 3, 60) for c in items]
        cands = coarse_periods(keys); surv = []
        for s, p in cands:
            ok = True
            for i in range(s, n - p):
                if items[i] == items[i + p]: continue
                r = H.lazy_compare(items[i], items[i + p], BUD)
                if r[0] != 'agree': ok = False; break
            if ok: surv.append((s, p))
        return (k, x, 'no-hnf', cands, surv)
    except H.BudgetExceeded as e: return (k, x, 'BUDGET', str(e), None)
if __name__ == '__main__':
    xs = [x for m in range(1, XMAX + 1) for x in H.terms(m)]
    jobs = [(k, x) for k in range(1, KMAX + 1) for x in xs]
    print(f"{len(jobs)} terms S (S^k X) (S (S S)) (S S), k <= {KMAX}, |X| <= {XMAX}; K={KS}, budget {BUD}", flush=True)
    t0 = time.time(); tally = {}
    with Pool(W, initializer=init, initargs=(XMAX,)) as pl:
        for k, x, tag, cands, surv in pl.imap_unordered(check, jobs, chunksize=2):
            if tag == 'no-hnf' and surv:
                tally[(k, tuple(sorted({p for _, p in surv})))] = tally.get((k, tuple(sorted({p for _, p in surv}))), 0) + 1
                print(f"SURVIVOR k={k} X={H.show(x)}: coarse {cands[:4]} lazy-periodic {surv[:4]}", flush=True)
            elif tag != 'no-hnf': tally[tag] = tally.get(tag, 0) + 1
    print(f"done: survivors by (k, periods) and other tags: {tally} ({time.time()-t0:.0f}s)", flush=True)
