# Stage 431: reading-path search. For two items sawItem(j, b), sawItem(j2, b) of the same sawtooth cycle, find the
# BFS first difference of the lazy peeling trees, and print the tower anatomy of every node along the path.
# Soundness rule: ('L', n) vs ('L', m) is NOT a separation (the item count depends on the window), so L kinds compare
# equal and children are zipped up to the shorter list. N/H/L differ soundly from each other; H k vs H k' (k != k')
# and N nf vs N nf' (nf != nf') are sound.
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "20"); os.environ.setdefault("HC_LZ_HORIZON", "200")
from collections import deque
import stage416_hc as H
import stage431_engine as E
# stage430_towers reads sys.argv at import (its own K, D, BUDGET); hide ours while importing
_argv = sys.argv; sys.argv = [sys.argv[0]]
from stage430_towers import describe, layers3, label
sys.argv = _argv

BUDGET = 200_000
BS = [6, 8, 10, 12, 16, 20, 30]   # b = 40 dropped: far over the ten-minute limit (b = 30 is already ~1 min per pair)

def set_window(b, slack=8):
    H.LZ_ITEMS = b + slack; H.LZ_HORIZON = 10 * (b + slack)

def kinds_differ(kx, ky):
    if kx[0] == 'L' and ky[0] == 'L': return False
    return kx != ky

def sound_first_difference(t, u, budget):
    q = deque([(t, u, 0, ())]); n = 0
    while q and n < budget:
        x, y, d, path = q.popleft(); n += 1
        if x == y: continue
        kx, cx = H.node(x); ky, cy = H.node(y)
        if kinds_differ(kx, ky): return d, path, (kx, ky)
        for j, (a, c) in enumerate(zip(cx, cy)): q.append((a, c, d + 1, path + (j,)))
    return None, None, None

def walk(t, path):
    nodes = [t]
    for i in path:
        t = H.node(t)[1][i]; nodes.append(t)
    return nodes

def reading_table(b, j, j2, slack=8):
    set_window(b, slack)
    t, u = E.sawItem(j, b), E.sawItem(j2, b)
    depth, path, kinds = sound_first_difference(t, u, BUDGET)
    if depth is None:
        return dict(depth=None, path=None, kinds=None, nodes_t=[], nodes_u=[])
    nt, nu = walk(t, path), walk(u, path)
    return dict(depth=depth, path=path, kinds=tuple(label(k) for k in kinds), kindtuples=kinds,
                nodes_t=[describe(x, layers3, 5) for x in nt], nodes_u=[describe(x, layers3, 5) for x in nu])

def pairs(b):
    ps = [(b - 1, b - 2), (b - 1, 0), (3, 2), (1, 0)]
    return [(j, k) for j, k in ps if j <= b - 1 and k <= b - 1 and j != k]

def short(k): return f"{k[0]}{k[1] if k[0] == 'H' else ''}"

def run_pair(b, j, j2):
    """print the table for one pair; returns its PATH-SUMMARY line"""
    r = reading_table(b, j, j2)
    print(f"\n=== b={b} j={j} j'={j2}", flush=True)
    if r["depth"] is None:
        print("  no sound difference within budget")
        return f"b={b} j={j} j'={j2} depth=None path=None kinds=None"
    print(f"  depth {r['depth']} path {r['path']} kinds {r['kinds'][0]} | {r['kinds'][1]}")
    for i, (a, c) in enumerate(zip(r["nodes_t"], r["nodes_u"])):
        print(f"  node {i}: t: {a}\n          u: {c}")
    kx, ky = r["kindtuples"]
    return f"b={b} j={j} j'={j2} depth={r['depth']} path={r['path']} kinds={short(kx)}|{short(ky)}"

if __name__ == '__main__':
    # one pair per process: the hash-consed term tables of the lazy comparison grow to ~10 GB within one b = 30 run
    if len(_argv) == 5 and _argv[1] == 'wide':
        r = reading_table(*map(int, _argv[2:5]), slack=20)
        print(f"depth={r['depth']} path={r['path']} kinds={short(r['kindtuples'][0])}|{short(r['kindtuples'][1])}")
        sys.exit(0)
    if len(_argv) > 1:
        line = run_pair(*map(int, _argv[1:4]))
        print("SUMMARY-LINE"); print(line)
        sys.exit(0)
    import subprocess
    summary = []
    for b in BS:
        for j, j2 in pairs(b):
            out = subprocess.run([sys.executable, __file__, str(b), str(j), str(j2)], capture_output=True, text=True, check=True).stdout
            body, line = out.split("SUMMARY-LINE\n")
            print(body, end="", flush=True)
            summary.append(line.strip())
    print("\nNOTE: b = 40 skipped (b = 30 already costs about a minute and 9 GB per pair; the full table would exceed ten minutes locally)")
    print("\nWINDOW-CHECK b=8 (j, j')=(3, 2): window 28 items / 280 horizon instead of 16 / 160; expected depth=2 path=(14, 10) kinds=H2|L")
    out = subprocess.run([sys.executable, __file__, "wide", "8", "3", "2"], capture_output=True, text=True, check=True).stdout.strip()
    print(out)
    print("WINDOW-CHECK " + ("agrees" if out == "depth=2 path=(14, 10) kinds=H2|L" else "DIFFERS from the narrow window"))
    print("\nPATH-SUMMARY")
    for s in summary: print(s)
