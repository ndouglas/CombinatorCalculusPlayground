# Second-stage check of PERSISTENT pairs: bounded BFS joinability (all reducts up to B leaves), B increasing, time-boxed.
import sys, re, time, signal
from multiprocessing import Pool
from stage412_conv_probe import reducts, show, leaves
from stage413_pair import parse
class TO(Exception): pass
def _alarm(signum, frame): raise TO()
def check(pair):
    t, u = pair
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time()
    try:
        signal.alarm(int(sys.argv[2]) if len(sys.argv) > 2 else 300)
        for B in range(max(leaves(t), leaves(u)) + 4, 61, 4):
            if reducts(t, B) & reducts(u, B):
                signal.alarm(0); return (f'bfs-joined@{B}', t, u, time.time() - t0)
        signal.alarm(0); return ('bfs-open@60', t, u, time.time() - t0)
    except TO:
        return ('bfs-timeout', t, u, time.time() - t0)
if __name__ == '__main__':
    pairs = []
    for line in open(sys.argv[1]):
        m = re.match(r"\s*PERSISTENT.*?:\s*(.*?)\s+~\?\s+(.*?)\s*$", line)
        if m: pairs.append((parse(m.group(1)), parse(m.group(2))))
    print(f"{len(pairs)} persistent pairs", flush=True)
    stats = {}
    with Pool(8) as p:
        for tag, t, u, dt in p.imap_unordered(check, pairs):
            k = tag.split('@')[0]; stats[k] = stats.get(k, 0) + 1
            if k != 'bfs-joined': print(f"  {tag} ({dt:.0f}s): {show(t)}  ~?  {show(u)}", flush=True)
    print("bfs check:", stats)
