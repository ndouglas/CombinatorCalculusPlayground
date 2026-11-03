# Stage 422: the 40 twelve-leaf terms over the node budget are exponentially growing mixed streams. Cheap refutation
# of engine recurrences via Theorem C: a pair of NORMALIZING items (c_i, c_{i+p}) with different normal forms is not
# convertible, so no engine recurrence E_j ~ E_{j+p} with j < i. For each term and each period p ≤ PMAX, report the
# earliest such pair among the first M items (nf cap raised; items kept small by stopping at M).
import os, sys, re
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
IN = sys.argv[1]; W = int(sys.argv[2]); M = int(sys.argv[3]) if len(sys.argv) > 3 else 40; PMAX = 8
N = int(sys.argv[4]) if len(sys.argv) > 4 else 12  # leaf count of the census (initialises the hash-consed tables)
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze(); H.NF_STEPS = 20000; H.NF_SIZE = 4000
def exam(s):
    try:
        H.reset(); t = parse(s); items = H.permanent_items(t, 300)[:M]
        nfs = [H.nf(c) for c in items]
        ref = {}
        for p in range(1, PMAX + 1):
            for i in range(len(items) - p):
                a, b = nfs[i], nfs[i + p]
                if a is not None and b is not None and a != b: ref[p] = i; break
        return (s, len(items), sum(1 for n in nfs if n is not None), ref)
    except H.BudgetExceeded as e: return (s, -1, 0, str(e))
if __name__ == '__main__':
    terms = [m.group(1) for m in (re.match(r"BUDGET (.+?): ", l) for l in open(IN)) if m]
    print(f"{len(terms)} over-budget terms; first {M} items; periods 1..{PMAX}", flush=True)
    allp = 0
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, n, nn, ref in pl.imap_unordered(exam, terms, chunksize=1):
            if n < 0: print(f"BUDGET {s}: {ref}", flush=True); continue
            full = all(p in ref for p in range(1, PMAX + 1)); allp += full
            print(f"{'REFUTED-ALL' if full else 'PARTIAL'} {s}: {n} items, {nn} normal; earliest refuting pair per period {ref}", flush=True)
    print(f"done: all periods 1..{PMAX} refuted for {allp} / {len(terms)} terms", flush=True)
