# Stage 404b: C27' IN THE STRIP m ≤ M, FOR EVERY d — tail-free recurrence sets for U_m = 0 m 0 (m 0).
# By stage404_descent (hand law, exact, any tail): with e = d − 1 ≥ 1, m = a − d − 1 ≥ 1,
#     0 a 1 0 d  ⟶*  G(m, e) = 0 m 0 (m 0) (m−1)^e e  =  U_m (m−1)^e e .
# So divergence of every G(m, e), e ≥ 1, follows from divergence of U_m applied to the first B(m) tail
# items with the REST ARBITRARY. This script certifies, per instance, with the stage402_lib recurrence-set
# certifier started from a spine state with a SHORT, EXPLICIT argument list and NOTHING beyond it:
#   (U)  4 ≤ m ≤ M:  U_m alone                  (B(m) = 0: the head never reads a tail item)
#   (S1) m = 1:      U_1 0 0   (e ≥ 2)   and   U_1 0 1   (e = 1, i.e. (a, d) = (4, 2))
#   (S2) m = 2:      U_2 1 1   (e ≥ 2; and e = 1, where G(2, 1) = U_2 1 1 exactly)
#   (S3) m = 3:      U_3 2     (e ≥ 1)
# and shows B exactly for m ≤ 3: with one tail item fewer the head reduction gets STUCK (it needs the item).
# SOUNDNESS. The simulator runs the head reduction on the explicit stack; it reports HEADSTUCK when a rule
# needs an argument that is not there, so a certificate means the pre-marker run reads only the explicit
# items. At the marker the state is (re-checked by an independent replay) a member of the start config of a
# regular recurrence set whose closure is finite and never needs an item beyond its known ones (FAIL-REST
# otherwise) — the stage402_lib soundness argument: every member has a head step inside the set, and a
# config's denotation allows an ARBITRARY tail. Hence: the head reduction of the explicit state is
# infinite, and stays infinite under ANY further arguments (head steps of x ⃗t are head steps of x ⃗t ⃗r).
# NC head steps are {S,C} head (leftmost-outermost) steps, so the {S,C} term has no normal form (LO is
# normalizing; equivalently non-erasing orthogonal ⇒ WN ⇔ SN). Trust base = stage402 (the F and T
# lemmas used as accelerations are hand-proved in stage402_phase2_decode.py).
# CONSEQUENCE (with stage404_descent's hand law): for EVERY d ≥ 2 and d + 2 ≤ a ≤ d + 1 + M,
# S N_a N_1 S N_d has no normal form — C27' on the strip of width M above the diagonal, uniform in d.
# Heuristic parts (can only fail, never give a wrong OK): as stage402_certify (marker choice, context fit,
# (N0, W) tries, strides 1–16, K choices, closure caps).
# Also printed: the number of distinct attractor markers by m (the zoo keeps growing), and the ending of
# the F-orbit of (0, 0, c, c) that U_{c+2} launches (stage404_descent part 2) — irregular in c.
# Usage: python3 probes/stage404_tailfree.py [M=10000] [workers=8]
import sys, os, time, bisect
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from stage402_lib import atom, mk

TRIES = [(2000, 2000), (20000, 20000), (100000, 20000), (400000, 40000)]

def sim_of(items):
    s = L.Sim(0, 0, 0, jump=True); s.h = 0; s.stk = list(reversed(items)); return s
def certify_state(items, N0, W, nmark=6, cap=40000, strides=tuple(range(1, 17)), ncand=10):
    """stage402_lib.certify, started from the spine state 0 items (no tail at all)."""
    s = sim_of(items)
    while s.n < N0:
        if s.step() is None: return ("HEADSTUCK", s.n)
    cnt = Counter()
    for _ in range(W):
        if s.h == 0 and len(s.stk) >= 2: cnt[(s.stk[-1], s.stk[-2])] += 1
        if s.step() is None: return ("HEADSTUCK", s.n)
    cands = sorted([k for k, c in cnt.items() if c >= 3], key=lambda k: (L.SZ[k[0]] + L.SZ[k[1]], -cnt[k]))[:ncand]
    snap = (s.h, list(s.stk), s.n); fails = []
    for cp in (min(3000, cap), cap):
        for m1, m2 in cands:
            s = L.Sim(0, 0, 0); s.h, s.n = snap[0], snap[2]; s.stk = list(snap[1])
            r = L.try_marker(s, m1, m2, nmark, cp, strides, maxsteps=max(200000, 10 * W), budget=10 if cp < cap else 40)
            if isinstance(r, dict):
                r["marker"] = (L.shw(m1, 12), L.shw(m2, 12)); return r
            if r[0] == "HEADSTUCK": return r
            fails.append(r)
        if cp == cap: break
    return ("FAIL", fails[:2])
def U_items(m, tail): return [atom(m), atom(0), mk(m, (atom(0),))] + [atom(x) for x in tail]
def job(spec):
    label, m, tail = spec
    items = U_items(m, tail); t0 = time.time(); r = None
    for N0, W in TRIES:
        r = certify_state(items, N0, W)
        if isinstance(r, dict) or r[0] == "HEADSTUCK": break
    if isinstance(r, dict):
        s = sim_of(items)                                   # independent replay to the marker visit
        while s.n < r["n_marker"]:
            if s.step() is None: break
        its = tuple(reversed(s.stk[-len(r["start"]):]))
        ok = s.n == r["n_marker"] and s.h == 0 and L.member_start(r["grammar"], r["start"], its)
        return (label, m, tail, "CERT" if ok else "REPLAY-MISMATCH",
                (r["marker"], r["stride"], r["D"], r["K"], r["nt"], r["configs"], r["n_marker"]), round(time.time() - t0, 2))
    return (label, m, tail, r[0], str(r)[:100], round(time.time() - t0, 2))

if __name__ == "__main__":
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    nw = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    # exact B(m) for m ≤ 3: with fewer explicit tail items the head reduction is stuck
    print("== B(m) for m ≤ 3 (raw head reduction of U_m with k explicit tail items):")
    for m, tails in [(1, [[], [0]]), (2, [[], [1]]), (3, [[]])]:
        for t in tails:
            s = sim_of(U_items(m, t)); s.jump = False; n = 0
            while n < 10 ** 6 and s.step() is not None: n += 1
            print(f"   U_{m} {' '.join(map(str, t)) or '(no tail)'}: head reduction stuck after {n} NC steps"
                  if n < 10 ** 6 else f"   U_{m} {t}: not stuck in 10^6 steps")
    small = [("S1", 1, (0, 0)), ("S1", 1, (0, 1)), ("S2", 2, (1, 1)), ("S3", 3, (2,))]
    specs = small + [("U", m, ()) for m in range(4, M + 1)]
    t0 = time.time(); res = []
    with Pool(nw, maxtasksperchild=50) as pool:
        for r in pool.imap(job, specs, chunksize=4):
            res.append(r)
            label, m, tail, st, info, dt = r
            if label != "U" or st != "CERT" or m <= 40 or m % 500 == 0:
                if st == "CERT":
                    (m1, m2), stride, D, K, nt, nc, nm = info
                    print(f"{label} m={m:5d} tail={' '.join(map(str, tail)) or '-':4s} CERT  marker 0 {m1} {m2} …  "
                          f"stride {stride} D={D} K={K} nt {nt} configs {nc} (marker at macro step {nm}, {dt}s)", flush=True)
                else:
                    print(f"{label} m={m:5d} tail={tail} {st} {info} ({dt}s)", flush=True)
    c = Counter(r[3] for r in res)
    print(f"== census: {len(res)} instances ({len(small)} small + U_4 … U_{M}): {dict(c)}   wall {time.time() - t0:.0f}s")
    bad = [(r[0], r[1], r[2]) for r in res if r[3] != "CERT"]
    print("   not certified:", bad[:50], len(bad))
    Uok = sorted(r[1] for r in res if r[0] == "U" and r[3] == "CERT")
    Mfull = 3
    while Mfull + 1 in set(Uok): Mfull += 1
    print(f"   U_m certified for every 4 ≤ m ≤ {Mfull}")
    cfg = [r[4][5] for r in res if r[3] == "CERT"]
    print(f"   configs per recurrence set: min {min(cfg)}, max {max(cfg)}, total {sum(cfg)}")
    first = {}
    for r in res:
        if r[0] == "U" and r[3] == "CERT": first.setdefault((r[4][0], r[4][1]), r[1])
    fs = sorted(first.values())
    print("   distinct (marker, stride) attractor families among U_4 … U_m:",
          ", ".join(f"m≤{x}: {bisect.bisect(fs, x)}" for x in (50, 100, 300, 1000, 3000, 10000) if x <= M))
    print("== the F-orbit of (0, 0, c, c) launched by U_{c+2} (stage404_descent (U)): ending (a, b, 0, d), c = 2 … 41")
    out = []
    for cc in range(2, 42):
        q = (0, 0, cc, cc)
        while L.F_applies(q): q = L.F(*q)
        out.append(f"{cc}:{q[0]},{q[1]},{q[3]}")
    print("   " + "  ".join(out))
