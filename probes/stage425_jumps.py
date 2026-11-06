# Stage 425: locate the size jumps of the OPEN lazy-periodic survivors (stage422_deep output) and emit the pairs
# (i, i+p) that straddle them, for stage423_pairs.py. A pair straddles a jump when item i+p is larger than item i
# by more than DRIFT leaves (inside a block the sizes drift down by a constant).
import os, sys, re
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
IN = sys.argv[1]; N = int(sys.argv[2]); W = int(sys.argv[3]); K = int(sys.argv[4]) if len(sys.argv) > 4 else 400
M = int(sys.argv[5]) if len(sys.argv) > 5 else 60; DRIFT = 4
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def exam(job):
    s, st, p = job
    try:
        H.reset(); t = parse(s); items = H.permanent_items(t, K)[:M]
        sizes = [H.LV[c] for c in items]
        jumps = [i for i in range(st, len(sizes) - p) if sizes[i + p] > sizes[i] + DRIFT]
        return (s, st, p, sizes, jumps)
    except H.BudgetExceeded as e: return (s, st, p, [], str(e))
if __name__ == '__main__':
    jobs = []
    for line in open(IN):
        m = re.match(r"OPEN (.+?) \(s=(\d+), p=(\d+),", line)
        if m: jobs.append((m.group(1), int(m.group(2)), int(m.group(3))))
    print(f"{len(jobs)} open terms from {IN}; K={K}, first {M} items", flush=True)
    specs = []
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, st, p, sizes, jumps in pl.imap_unordered(exam, jobs, chunksize=1):
            print(f"{s} (s={st}, p={p}): sizes {sizes}", flush=True)
            print(f"  jump pairs {[(i, i + p) for i in jumps]}", flush=True)
            # Stage 428 lesson: which position of a block separates fastest is stream-specific (the smallest item for
            # the period-5 stream, the first item for the period-4 streams), so emit EVERY position of the first two
            # jump blocks; the cheapest pair in each block decides. Lead pairs are printed for information only.
            blocks = [i for k, i in enumerate(jumps) if k == 0 or jumps[k - 1] + 1 != i]
            leads = [min(range(i, min(i + p, len(sizes) - p)), key=lambda j: sizes[j]) for i in blocks]
            print(f"  lead pairs {[(i, i + p) for i in leads]}", flush=True)
            cut = blocks[2] if len(blocks) > 2 else len(sizes)
            for i in jumps:
                if i < cut: specs.append(f"{s}|{i}|{p}")
    print("PAIRS " + " ".join(f'"{x}"' for x in specs), flush=True)
