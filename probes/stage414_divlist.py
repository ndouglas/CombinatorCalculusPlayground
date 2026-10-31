# Stage 414: list the misfiled "divergent" terms. Re-test every term the census heuristic (3,000 LO steps / 400 leaves)
# calls divergent with caps STEPS / SIZE (argv 3, 4; cheap defaults catch the 12-leaf misfiles, which all normalize
# within 1,111 steps and 1,563 leaves), and print EVERY normalizing one with its leaf count, run length and nf size,
# plus a per-size breakdown. Known answer: `13 W 5000 5000` must report exactly 51 misfiled terms with <= 12 leaves.
import sys, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, lo_step, leaves, show
import stage413_inf as I
STEPS, SIZE = 5000, 5000
def big_nf(t):
    u = t; mx = leaves(t)
    for k in range(STEPS):
        v = lo_step(u)
        if v is None: return ('NORMALIZES', k, mx, leaves(u), t)
        n = leaves(v); mx = max(mx, n)
        if n > SIZE: return ('size-cap', k, mx, 0, t)
        u = v
    return ('step-cap', STEPS, mx, 0, t)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    if len(sys.argv) > 4: STEPS, SIZE = int(sys.argv[3]), int(sys.argv[4])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=500)) if n is None]
        print(f"<= {N}: {len(allt)} terms; heuristically divergent {len(divs)}; re-testing with {STEPS} steps / {SIZE} leaves", flush=True)
        stats = {}; found = []
        for tag, k, mx, nf, t in p.imap_unordered(big_nf, divs, chunksize=50):
            stats[tag] = stats.get(tag, 0) + 1
            if tag == 'NORMALIZES': found.append((leaves(t), k, mx, nf, t))
    print(f"result: {stats}  ({time.time()-t0:.0f}s)")
    bysize = {}
    for n, *_ in found: bysize[n] = bysize.get(n, 0) + 1
    divsize = {}
    for t in divs: divsize[leaves(t)] = divsize.get(leaves(t), 0) + 1
    print("misfiled by leaf count:", dict(sorted(bysize.items())), " of heuristically divergent:", dict(sorted(divsize.items())))
    for n, k, mx, nf, t in sorted(found, key=lambda e: (e[0], e[1], e[2])): print(f"   [{n}] {show(t)}  normalizes in {k} steps, max {mx} leaves, nf {nf} leaves")
