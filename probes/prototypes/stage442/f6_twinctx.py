# f6: twin pair y ~ext y' (same nf of y v), placed in every context C over {S, hole} with <= M leaves;
# keep C[y] no-hnf (heuristic), compare INF(C[y]) vs INF(C[y']) lazily; INF-agreeing pairs -> conv search.
import os, sys, collections, itertools, time
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage416_hc as H
from stage417_decreasing import parse
M = int(sys.argv[1]); BUDGET = int(sys.argv[2])
Y1 = parse(sys.argv[3] if len(sys.argv) > 3 else 'S (S (S S) S) (S S S)')
Y2 = parse(sys.argv[4] if len(sys.argv) > 4 else 'S (S S (S S S)) (S (S S S) S)')
H.freeze()
def shapes(n):
    if n == 1: return ['L']
    return [(f, x) for k in range(1, n) for f in shapes(k) for x in shapes(n - k)]
def nleaves(s): return 1 if s == 'L' else nleaves(s[0]) + nleaves(s[1])
def build(s, labels, y, it):
    if s == 'L': return y if next(it) else H.S
    f = build(s[0], labels, y, it); x = build(s[1], labels, y, it); return H.app(f, x)
def nohnf(t, K=600):
    us = H.head_items(t, K)
    return len(us) > K
tally = collections.Counter(); keep = []
t0 = time.time()
for n in range(1, M + 1):
    for s in shapes(n):
        for labels in itertools.product((0, 1), repeat=n):
            if not any(labels): continue
            H.reset()
            try:
                a = build(s, labels, Y1, iter(labels)); b = build(s, labels, Y2, iter(labels))
                if not nohnf(a): tally['hnf-or-nf'] += 1; continue
                if not nohnf(b): tally['MISMATCH-hnf'] += 1; continue
                r, nodes = H.lazy_compare(a, b, BUDGET)
                tally[r] += 1
                if r == 'agree':
                    c = H.conv(a, b, 24)
                    tally[('agree', c)] += 1
                    keep.append((n, s, labels, c, nodes))
            except H.BudgetExceeded:
                tally['budget'] += 1
    print(f"n<={n}", dict(tally), f"{time.time()-t0:.0f}s", flush=True)
    for k in keep: print("AGREE", k, flush=True)
    keep.clear()
print(dict(tally), f"{time.time()-t0:.0f}s")
for k in keep[:30]: print("AGREE", k)
