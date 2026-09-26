# Stage 402c: WHICH PHASE-2 STARTS HALT? The grid a, b ∈ [1, M], d ∈ [0, M] of NC states 0 a b 0 d.
#  HALT   the leftmost-outermost NC normalizer reaches a normal form (fuel FUEL NC steps; exact);
#  CERT   divergence certified by a recurrence set (stage402_lib.certify, as in stage402_certify.py,
#         tries (N0, W) = (1e5, 2e4), (4e5, 4e4));
#  HNF    the head reduction stops (a head normal form) but the arguments were not normalized
#         within the fuel — undecided;
#  UNK    neither.
# The orbit endings (stage402_certify) are points of this grid with d ≈ a, b; the question is
# whether the halting set is small. It is not: see the census. Printed: the census, the halting set
# by d, the halting fraction by (a − d, b − d) bands, which orbit endings (k ≤ 2000) lie in the
# halting set, and the halting points with a, b ≥ 1 that ALSO satisfy the endings' visible
# constraints (a ≤ d + 1, b ≤ d + 1, d ≥ 1).
# Usage: python3 probes/stage402_phase2_grid.py [M=40] [FUEL=20000] [workers=8]
import sys, os, time, threading
from collections import Counter, defaultdict
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L

M = int(sys.argv[1]) if len(sys.argv) > 1 else 40
FUEL = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
NW = int(sys.argv[3]) if len(sys.argv) > 3 else 8

def classify(p):
    a, b, d = p
    f = L.phase2_fate(a, b, d, FUEL)
    if f[0] == "HALT": return (a, b, d, "HALT", f[1])
    for N0, W in [(100000, 20000), (400000, 40000)]:
        r = L.certify(a, b, d, N0, W)
        if isinstance(r, dict): return (a, b, d, "CERT", r["configs"])
        if r[0] == "HEADSTUCK": return (a, b, d, "HNF", r[1])
    return (a, b, d, "UNK", 0)
def job(chunk):
    out = []
    def run():
        for p in chunk:
            try: out.append(classify(p))
            except RecursionError: out.append(p + ("UNK", -1))
    threading.stack_size(1 << 29)
    t = threading.Thread(target=run); t.start(); t.join()
    return out

if __name__ == "__main__":
    pts = [(a, b, d) for a in range(1, M + 1) for b in range(1, M + 1) for d in range(0, M + 1)]
    chunks = [pts[i:i + 41] for i in range(0, len(pts), 41)]
    t0 = time.time(); res = []
    with Pool(NW, maxtasksperchild=1) as pool:
        for out in pool.imap_unordered(job, chunks): res.extend(out)
    res.sort()
    c = Counter(r[3] for r in res)
    print(f"== grid a, b ∈ [1, {M}], d ∈ [0, {M}]: {len(res)} starts; fuel {FUEL}; wall {time.time() - t0:.0f}s")
    print("   census:", dict(c))
    halts = [(a, b, d) for a, b, d, st, _ in res if st == "HALT"]
    hs = set(halts)
    byd = Counter(d for a, b, d in halts)
    print("   halting count by d (out of", M * M, "each):", [byd[d] for d in range(M + 1)])
    print("   normal-form sizes of halting starts:", sorted(Counter(r[4] for r in res if r[3] == 'HALT').items())[:25])
    band = defaultdict(lambda: [0, 0])
    for a, b, d, st, _ in res:
        if d == 0: continue
        key = (max(-3, min(3, a - d)), max(-3, min(3, b - d)))
        band[key][1] += 1; band[key][0] += st == "HALT"
    print("   halting fraction by (a−d, b−d) clipped to [−3, 3], d ≥ 1:")
    for x in range(-3, 4):
        print("     a−d=%+d: " % x + "  ".join("%4.2f" % (band[(x, y)][0] / band[(x, y)][1]) if band[(x, y)][1] else "  - "
                                           for y in range(-3, 4)))
    E = [e for e in L.phase2_endings(2000) if e[1] <= M and e[2] <= M and e[3] <= M]
    print(f"   orbit endings (k ≤ 2000) inside the grid: {len(E)}; in the halting set:",
          [(k, a, b, d) for k, a, b, d in E if (a, b, d) in hs])
    print("   orbit endings inside the grid, fate:", Counter(st for a, b, d, st, _ in res if (a, b, d) in {(e[1], e[2], e[3]) for e in E}))
    cons = [p for p in halts if p[2] >= 1 and p[0] <= p[2] + 1 and p[1] <= p[2] + 1]
    print(f"   halting starts with d ≥ 1, a ≤ d+1, b ≤ d+1: {len(cons)}; the first 60:", cons[:60])
    print("   non-HALT, non-CERT starts:", [(r[0], r[1], r[2], r[3]) for r in res if r[3] in ("HNF", "UNK")][:80])
