# Stage 414: HOW MANY "DIVERGENT" TERMS ARE MISFILED MONSTERS? Re-test every term that the census heuristic (3,000 LO
# steps / 400 leaves) calls divergent, with caps raised to STEPS / SIZE. Reports how many normalize after all, the
# largest normal form and longest run seen, and examples.
import sys, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, lo_step, leaves, show
import stage413_inf as I
STEPS, SIZE = 300000, 60000
def big_nf(t):
    u = t; mx = leaves(t)
    for k in range(STEPS):
        v = lo_step(u)
        if v is None: return ('NORMALIZES', k, mx, t)
        n = leaves(v); mx = max(mx, n)
        if n > SIZE: return ('size-cap', k, mx, t)
        u = v
    return ('step-cap', STEPS, mx, t)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2]); t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=500)) if n is None]
        print(f"<= {N}: {len(allt)} terms; heuristically divergent {len(divs)}; re-testing with {STEPS} steps / {SIZE} leaves", flush=True)
        stats = {}; examples = []; maxrun = 0; maxsize = 0
        for tag, k, mx, t in p.imap_unordered(big_nf, divs, chunksize=20):
            stats[tag] = stats.get(tag, 0) + 1
            if tag == 'NORMALIZES':
                examples.append((k, mx, t)); maxrun = max(maxrun, k); maxsize = max(maxsize, mx)
    print(f"result: {stats}  ({time.time()-t0:.0f}s)")
    print(f"misfiled normalizing terms: {len(examples)}; longest LO run among them {maxrun} steps; largest intermediate {maxsize} leaves")
    for k, mx, t in sorted(examples, key=lambda e: -e[1])[:15]: print(f"   {show(t)}  normalizes in {k} steps, max size {mx}")
