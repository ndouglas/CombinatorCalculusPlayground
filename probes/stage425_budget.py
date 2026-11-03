# Stage 425: close the periods that the normal-form refuter (stage422_fastfamily) left open for the over-budget terms.
# Input: a stage422_fastfamily output file. For each PARTIAL/BUDGET term and each period p in 1..PMAX not yet refuted
# there, lazily compare the early item pairs (i, i+p), i < M, at budget BUD; one 'differs' refutes every engine
# recurrence E_j ~ E_{j+p} with j < i (Theorem C). Prints the earliest refuting pair per period, and OPEN periods.
import os, sys, re, ast
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
IN = sys.argv[1]; N = int(sys.argv[2]); W = int(sys.argv[3])
M = int(sys.argv[4]) if len(sys.argv) > 4 else 12; BUD = int(sys.argv[5]) if len(sys.argv) > 5 else 2000; PMAX = 8
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def exam(job):
    s, missing = job
    try:
        H.reset(); t = parse(s); items = H.permanent_items(t, 300)[:M + PMAX]
        ref = {}
        for p in missing:
            for i in range(min(M, len(items) - p)):
                r = H.lazy_compare(items[i], items[i + p], BUD)
                if r[0] == 'differs': ref[p] = (i, r[1]); break
        return (s, missing, len(items), ref)
    except H.BudgetExceeded as e: return (s, missing, -1, str(e))
if __name__ == '__main__':
    jobs = []
    for line in open(IN):
        m = re.match(r"(PARTIAL|BUDGET) (.+?): (?:.*?per period (\{.*\}))?", line)
        if not m: continue
        ref = ast.literal_eval(m.group(3)) if m.group(3) else {}
        missing = [p for p in range(1, PMAX + 1) if p not in ref]
        jobs.append((m.group(2), missing))
    print(f"{len(jobs)} terms with open periods from {IN}; i < {M}, budget {BUD}", flush=True)
    tally = {}
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, missing, n, ref in pl.imap_unordered(exam, jobs, chunksize=1):
            if n < 0: tag = 'BUDGET'
            else:
                left = [p for p in missing if p not in ref]; tag = 'OPEN' if left else 'REFUTED'
            tally[tag] = tally.get(tag, 0) + 1
            print(f"{tag} {s}: periods {missing} -> {ref}" + (f" open {left}" if n >= 0 and left else ''), flush=True)
    print(f"done: {tally}", flush=True)
