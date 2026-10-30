# Stage 413: triage of the INF_4-equal pairs the fuel-24 search could not settle.
# For each unknown pair: (1) compare INF at depth 8 with a longer permanence horizon (a deeper difference = not a
# counterexample, just an INF_4 collision); (2) otherwise re-run the convertibility search with fuel 48, depth 10;
# (3) what remains is PERSISTENT — a candidate counterexample to C3, printed in full.
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
def inf4(t): return (t, I.INF(t, 4))
def triage(pair):
    t, u = pair
    a, b = I.INF(t, 8, 240), I.INF(u, 8, 240)
    if a != b: return ('inf8-differs', t, u)
    r = I.conv(t, u, 48, 10)
    if r is True: return ('joined-fuel48', t, u)
    if r is False: return ('refuted-deep', t, u)
    return ('PERSISTENT', t, u)
def unknown_pairs(args):
    key, ts = args
    out = []
    for t, u in itertools.combinations(ts, 2):
        if I.conv(t, u, 24) is None: out.append((t, u))
    return out
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        unk = [pr for out in p.imap_unordered(unknown_pairs, jobs) for pr in out]
        print(f"<= {N} leaves: {len(unk)} unknown pairs at fuel 24 ({time.time()-t0:.0f}s)", flush=True)
        res = {}
        pers = []
        for tag, t, u in p.imap_unordered(triage, unk, chunksize=4):
            res[tag] = res.get(tag, 0) + 1
            if tag == 'PERSISTENT': pers.append((t, u))
    print("triage:", res, f"({time.time()-t0:.0f}s)")
    for t, u in pers[:60]: print("  PERSISTENT:", show(t), " ~? ", show(u))
