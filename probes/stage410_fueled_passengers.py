# Stage 410: FUELED MACHINES WITH PASSENGERS (hand screen, run locally, 8 workers, 2646 s). Negative: no q·m boundary.
# Spines: fueled machines with passengers. Spines  h X1 .. Xk  where exactly one item is a closed
# normal form of 5 leaves (as run; 6 was too slow locally) (the "machine", any position incl. head) and the others are the numeral holes
# Q (fuel), M (stash), D (target), each once, plus optionally one extra leaf S or C. Screen for halting
# sets depending on all three numerals; print grids.
import sys, os, itertools, time
from poolguard import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import Heap, normalize, build, render, closed_normal, from_spine, top_active, leaves
HP = None
def fate(t, env, fuel, cap):
    global HP
    if HP is None or len(HP[0].L) > 200000: HP = [Heap()]
    return normalize(HP[0], build(HP[0], t, env), fuel, cap)[0]
def depends_all(pts):
    """pts: {(q,m,d): fate}. True if no projection to two coords determines the (non-U) fate."""
    for drop in (0, 1, 2):
        cls = {}; ok = True
        for k, f in pts.items():
            if f == 'U': continue
            key = k[:drop] + k[drop+1:]
            if cls.setdefault(key, f) != f: ok = False; break
        if ok: return False
    return True
def work(t):
    p1 = {}
    for q in range(4):
        for m in range(4):
            for d in range(4):
                p1[(q, m, d)] = fate(t, {'Q': q, 'M': m, 'D': d}, 300, 3000)
    vals = set(p1.values()) - {'U'}
    if len(vals) < 2: return None
    if not depends_all(p1): return None
    p2 = {}
    for q in range(7):
        for m in range(7):
            for d in range(25):
                p2[(q, m, d)] = fate(t, {'Q': q, 'M': m, 'D': d}, 4000, 40000)
    if not depends_all(p2): return None
    nU = sum(f == 'U' for f in p2.values())
    return (t, p2, nU)
def families():
    NF = closed_normal(5)
    small = ["S", "C"]
    for mach in NF:
        for perm in itertools.permutations(['Q', 'M', 'D']):
            base = list(perm)
            for pos in range(4):
                sp = base[:pos] + [mach] + base[pos:]
                t = from_spine(sp)
                if top_active(t): yield t
                for extra in small:
                    for pos2 in range(len(sp) + 1):
                        sp2 = sp[:pos2] + [extra] + sp[pos2:]
                        t2 = from_spine(sp2)
                        if top_active(t2): yield t2
def main():
    t0 = time.time(); n = 0; out = []
    with Pool(8) as pool:
        for r in pool.imap_unordered(work, families(), chunksize=32):
            n += 1
            if r is not None: out.append(r)
    print(f"families {n}, 3-variable survivors {len(out)}, {time.time()-t0:.0f}s")
    out.sort(key=lambda x: (x[2], leaves(x[0]), render(x[0])))
    for t, p2, nU in out:
        print(f"\n== {render(t)}   U={nU}")
        for m in range(1, 7):
            print(f"  m={m}: rows q=0..6, cols d=0..24")
            for q in range(7):
                print("    ", ''.join(p2[(q, m, d)] for d in range(25)))
if __name__ == '__main__': main()
