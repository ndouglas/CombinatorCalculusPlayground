# Stage 417: DO PERMANENT ITEMS GROW WITHOUT BOUND? Theorem B (notes §11) says every no-hnf S-term's permanent items
# are unbounded in size (bounded items ⟹ bounded engines ⟹ a literal spiral, impossible by Waldmann). Sanity check:
# for every no-hnf term ≤ N leaves take the permanent items reachable in K head steps and compare the largest item in
# the first half of the stream with the largest in the second half; a stream whose running maximum stalls over its
# whole second half is a plateau suspect and is re-examined with a longer horizon.
import sys, time
from poolguard import Pool
import stage416_hc as H
K = 400; K2 = 1600
def sizes(t, k):
    H.reset()
    return [H.LV[c] for c in H.permanent_items(t, k)]
def analyse(t):
    s = sizes(t, K); n = len(s)
    if n < 8: return (t, n, None, None, None)
    a, b = max(s[: n // 2]), max(s[n // 2 :])
    run = 0; best = 0; m = 0
    for x in s:                         # longest stretch without a new running maximum
        if x > m: m = x; run = 0
        else: run += 1; best = max(best, run)
    return (t, n, a, b, best)
def recheck(t):
    s = sizes(t, K2); n = len(s)
    return (t, n, max(s[: n // 2]), max(s[n // 2 :]), s[-12:])
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in H.terms(n)]
    with Pool(W, initializer=H.init, initargs=(N,)) as p:
        cls = p.map(H.classify, allt, chunksize=200)
        nohnf = [t for t, c in cls if c == 'nohnf']
        print(f"<= {N}: {len(allt)} terms, no-hnf {len(nohnf)} ({time.time()-t0:.0f}s)", flush=True)
        grow = stall = short = 0; suspects = []; plateau = {}
        for t, n, a, b, best in p.imap_unordered(analyse, nohnf, chunksize=10):
            if a is None: short += 1; continue
            if b > a: grow += 1
            else: stall += 1; suspects.append(t)
            plateau[best] = plateau.get(best, 0) + 1
        print(f"items in {K} head steps: second-half max > first-half max for {grow} terms; not for {stall}; "
              f"too few items {short} ({time.time()-t0:.0f}s)", flush=True)
        print(f"longest stall of the running maximum (stall length: terms): {sorted(plateau.items())}", flush=True)
        if suspects:
            print(f"re-examining {len(suspects)} stalled streams with K = {K2}:", flush=True)
            still = 0
            for t, n, a, b, tail in p.imap_unordered(recheck, suspects, chunksize=1):
                if b <= a:
                    still += 1
                    print(f"  STILL FLAT: {H.show(t)}  items {n}  max first/second half {a}/{b}  tail {tail}", flush=True)
            print(f"stalled at K = {K2}: {still} / {len(suspects)} ({time.time()-t0:.0f}s)", flush=True)
