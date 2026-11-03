# Stage 423: period-1 refutation for the over-budget family (stage422_fastfamily left period 1 open because its
# normal items are never adjacent). Lazy-compare adjacent early items (small) at a modest budget; one 'differs'
# refutes an engine recurrence E_j ~ E_{j+1} for j < i (Theorem C).
import os, sys, re
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
IN = sys.argv[1]; W = int(sys.argv[2]); M = int(sys.argv[3]) if len(sys.argv) > 3 else 10; BUD = int(sys.argv[4]) if len(sys.argv) > 4 else 500
N = int(sys.argv[5]) if len(sys.argv) > 5 else 12  # leaf count of the census
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def exam(s):
    try:
        H.reset(); t = parse(s); items = H.permanent_items(t, 300)[:M + 1]
        for i in range(min(M, len(items) - 1)):
            r = H.lazy_compare(items[i], items[i + 1], BUD)
            if r[0] == 'differs': return (s, 'REFUTED', i, r[1])
        return (s, 'OPEN', None, None)
    except H.BudgetExceeded as e: return (s, 'BUDGET', None, str(e))
if __name__ == '__main__':
    terms = [m.group(1) for m in (re.match(r"BUDGET (.+?): ", l) for l in open(IN)) if m]
    tally = {}
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, tag, i, info in pl.imap_unordered(exam, terms, chunksize=1):
            tally[tag] = tally.get(tag, 0) + 1
            print(f"{tag} {s}: pair ({i}, {i+1 if i is not None else None}) {info}", flush=True)
    print(f"done: {tally}", flush=True)
