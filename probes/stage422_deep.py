# Stage 422: batch deep examination of lazy-periodic survivors, under poolguard and the per-task node budget.
# Input: a stage416_verify output file (SURVIVOR lines). For each survivor (term, start s, period p) compare the pairs
# (i, i+p), i in [s, s+PAIRS), with the lazy INF comparison at budget BUD; by Theorem C (Stage 420) one separated pair
# refutes an engine recurrence of period p. Prints SEPARATED (first difference) or OPEN (all pairs agree to budget).
import sys, re, time
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse as T
IN = sys.argv[1]; N = int(sys.argv[2]); W = int(sys.argv[3]); K = int(sys.argv[4]) if len(sys.argv) > 4 else 400
BUD = int(sys.argv[5]) if len(sys.argv) > 5 else 10000; PAIRS = int(sys.argv[6]) if len(sys.argv) > 6 else 8
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def exam(args):
    s_str, st, p = args
    try:
        H.reset(); t = T(s_str); items = H.permanent_items(t, K); n = len(items)
        res = []
        for i in range(st, min(st + PAIRS, n - p)):
            r = H.lazy_compare(items[i], items[i + p], BUD)
            res.append((i, r[1] if r[0] == 'agree' else -r[1]))   # negative = differs at that node
            if r[0] != 'agree': return (s_str, st, p, n, 'SEPARATED', res)
        return (s_str, st, p, n, 'OPEN', res)
    except H.BudgetExceeded as e: return (s_str, st, p, -1, 'BUDGET', str(e))
if __name__ == '__main__':
    jobs = []
    for line in open(IN):
        m = re.match(r"SURVIVOR (.+?): \d+ items, lazy-periodic \[\((\d+), (\d+)\)", line)
        if m: jobs.append((m.group(1), int(m.group(2)), int(m.group(3))))
    print(f"{len(jobs)} survivors from {IN}; K={K}, budget {BUD}, {PAIRS} pairs each", flush=True)
    t0 = time.time(); tally = {}
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s_str, st, p, n, tag, res in pl.imap_unordered(exam, jobs, chunksize=1):
            tally[tag] = tally.get(tag, 0) + 1
            print(f"{tag} {s_str} (s={st}, p={p}, {n} items): {res}", flush=True)
    print(f"done: {tally} ({time.time()-t0:.0f}s)", flush=True)
