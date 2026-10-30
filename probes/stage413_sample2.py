# Time-boxed triage: INF_8 split first; survivors get conv(fuel 32, depth 8) under a per-pair alarm.
import sys, itertools, time, signal
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show
import stage413_inf as I
class TO(Exception): pass
def _alarm(signum, frame): raise TO()
def inf4(t): return (t, I.INF(t, 4))
def unknown_pairs(args):
    key, ts = args
    return [(t, u) for t, u in itertools.combinations(ts, 2) if I.conv(t, u, 24) is None]
def classify(pair):
    t, u = pair
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time()
    try:
        signal.alarm(180)
        if I.INF(t, 8, 240) != I.INF(u, 8, 240): r = 'inf8-differs'
        else:
            c = I.conv(t, u, 32, 8)
            r = 'joined-deeper' if c is True else ('refuted-deeper' if c is False else 'open')
        signal.alarm(0)
    except TO:
        r = 'timeout'
    return (r, t, u, time.time() - t0)
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
        jobs = [(k, v) for k, v in classes.items() if len(v) >= 2]
        unk = [pr for out in p.imap_unordered(unknown_pairs, jobs) for pr in out]
        print(f"<= {N}: {len(unk)} unknown pairs at fuel 24", flush=True)
        stats = {}
        for tag, t, u, dt in p.imap_unordered(classify, unk, chunksize=1):
            stats[tag] = stats.get(tag, 0) + 1
            if tag in ('open', 'timeout'): print(f"  {tag.upper()} ({dt:.0f}s): {show(t)}  ~?  {show(u)}", flush=True)
    print("time-boxed triage:", stats, flush=True)
