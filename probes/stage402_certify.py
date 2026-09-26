# Stage 402b: PHASE-2 DIVERGENCE CERTIFIED, per instance, by regular recurrence sets.
# For every k in [lo, hi] whose phase-1 orbit ends at (a, b, 0, d) with a, b ≥ 1 (the Stage-400
# criterion's "non-halting" side), head-reduce the phase-2 start 0 a b 0 d in NC and look for a
# RECURRENCE SET (stage402_lib.py header): a marker (head 0, two fixed first arguments) whose
# visits carry D items; the items that change are fitted by one context each,
#     Y_r(j+1) = C_r[ Y_1(j), …, Y_D(j) ]   (every `stride`-th visit, from some offset),
# which gives the grammar  Y_r → base_r | C_r[Y_1 … Y_D];  explore() then closes the config
# (0; Y/constant items) under symbolic head steps (F/T jumps on all-numeral items), splits,
# folding and truncation to K items.
# "OK" = the closure is finite and never reads the arbitrary tail: every NC state of the set has a
# head step back into the set, so the phase-2 start (which reaches the set: its marker-visit state
# is a member by construction, re-checked by an independent replay) has an infinite head
# reduction. {S,C} consequence: w_k (S (C S C)) S has NO normal form. Proof chain per k:
#   w_k (S (C S C)) S ⟶¹³ S N_{k−1} N_{k−2} N_{k−2} N_{k−3}        (checked in stage402_phase2_decode)
#   ⟶* S N_a N_b S N_d  by the F-orbit                               (F: hand lemma, stage402_phase2_decode)
#   ⟶* marker state ∈ L  by the simulated head run (accelerated by the F and T hand lemmas)
#   and L is a recurrence set (machine-checked here); NC head steps are {S,C} head steps, so the LO
#   reduction is infinite ⇒ no normal form (LO normalizing; equivalently conservation: non-erasing
#   orthogonal ⇒ WN ⇔ SN, and the term is not SN).
# Heuristic parts (they can only fail, never produce a wrong OK): the marker choice, the context
# fit, the tries (N0, W) = (1e5, 2e4), (4e5, 4e4), (1.6e6, 8e4) macro steps, strides 1–16, K ∈ {D,
# D+1, D+2, D+4, 2D}, closure cap 4e4 configs (a cheap pass at 3e3 first).
# Output: one line per k (marker, stride, D, K, #nonterminals, #configs), then the census.
# Usage: python3 probes/stage402_certify.py [lo=3] [hi=2000] [workers=8]
import sys, time, os, threading
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L

TRIES = [(100000, 20000), (400000, 40000), (1600000, 80000)]
def job(e):
    # deep terms: run in a thread with a large C stack (a Python-level RecursionError is reported)
    out = []
    def run():
        try: out.append(job_inner(e))
        except RecursionError: out.append((e[0], e[1], e[2], e[3], "NOCERT", "RecursionError", None, 0))
    threading.stack_size(1 << 29)
    t = threading.Thread(target=run); t.start(); t.join()
    return out[0]
def job_inner(e):
    k, a, b, d = e
    t0 = time.time(); r = None
    for N0, W in TRIES:
        r = L.certify(a, b, d, N0, W)
        if isinstance(r, dict) or r[0] == "HEADSTUCK": break
    if isinstance(r, dict):
        # independent replay: the marker-visit state is a member of the start config
        s = L.Sim(a, b, d)
        while s.n < r["n_marker"]: s.step()
        items = tuple(reversed(s.stk[-len(r["start"]):]))
        ok = s.h == 0 and L.member_start(r["grammar"], r["start"], items)
        fam = (r["marker"], r["stride"], r["D"], r["K"], r["nt"], r["configs"])
        return (k, a, b, d, "CERT" if ok else "REPLAY-MISMATCH", fam, N0, round(time.time() - t0, 1))
    if r[0] == "HEADSTUCK":
        return (k, a, b, d, "HEADSTUCK", r[1], None, round(time.time() - t0, 1))
    return (k, a, b, d, "NOCERT", str(r)[:120], N0, round(time.time() - t0, 1))

if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    nw = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    E = [e for e in L.phase2_endings(hi) if e[0] >= lo]
    print(f"== phase-2 endings (a, b ≥ 1) with {lo} ≤ k ≤ {hi}: {len(E)}", flush=True)
    t0 = time.time(); res = []
    with Pool(nw, maxtasksperchild=1) as pool:
        for r in pool.imap(job, E, chunksize=1):
            res.append(r)
            k, a, b, d, st, info, n0, dt = r
            if st == "CERT":
                (m1, m2), stride, D, K, nt, nc = info
                print(f"k={k:5d} ({a},{b},0,{d})  CERT  marker 0 {m1} {m2} …  stride {stride}  D={D}  K={K}  "
                      f"nonterminals {nt}  configs {nc}  (N0={n0}, {dt}s)", flush=True)
            else:
                print(f"k={k:5d} ({a},{b},0,{d})  {st}  {info}  ({dt}s)", flush=True)
    c = Counter(r[4] for r in res)
    print(f"== census, {len(res)} endings: {dict(c)}   wall {time.time() - t0:.0f}s")
    print("   not certified:", [r[0] for r in res if r[4] != "CERT"])
    fam = Counter((r[5][0], r[5][1]) for r in res if r[4] == "CERT")
    print(f"   distinct (marker, stride) families: {len(fam)}; the 15 most common:")
    for (m, st), n in fam.most_common(15): print(f"     {n:5d}  marker 0 {m[0]} {m[1]} …  stride {st}")
    cfg = [r[5][5] for r in res if r[4] == "CERT"]
    if cfg: print(f"   configs per recurrence set: min {min(cfg)}, max {max(cfg)}, total {sum(cfg)}")
