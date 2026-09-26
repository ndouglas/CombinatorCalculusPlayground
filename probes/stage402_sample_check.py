# Stage 402f: an EMPIRICAL CROSS-CHECK of the recurrence-set checker (stage402_lib.explore).
# For each certified phase-2 ending (every STEP-th k ≤ K), rebuild its certificate and draw random
# CONCRETE members of the start config's denotation: nonterminals expanded by random productions
# (recursive production with probability 1/2, forced base production beyond depth DEPTH or after
# 2000 recursive choices), plus a
# random tail of small NC terms. If the checker is sound, head reduction of every such member runs
# FUEL steps without getting stuck (each member lies in a set where every state has a head step).
# Also re-reduces, for each k, the members to depth 0 (the base itself, i.e. the actual reduct).
# Usage: python3 probes/stage402_sample_check.py [K=2000] [STEP=20] [SAMPLES=6] [DEPTH=6] [FUEL=20000]
import sys, os, random, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from stage402_lib import mk, atom, H, A

K = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
STEP = int(sys.argv[2]) if len(sys.argv) > 2 else 20
SAMPLES = int(sys.argv[3]) if len(sys.argv) > 3 else 6
DEPTH = int(sys.argv[4]) if len(sys.argv) > 4 else 6
FUEL = int(sys.argv[5]) if len(sys.argv) > 5 else 20000

NTM = {}
def has_nt(t):
    r = NTM.get(t)
    if r is None:
        r = H[t] < 0 or any(has_nt(x) for x in A[t]); NTM[t] = r
    return r
def expand(G, t, depth, rng, budget):
    """A random concrete member of L(t) (t symbolic); budget[0] bounds the number of recursive
    choices (beyond it every nonterminal takes its base production)."""
    if not has_nt(t): return t                     # concrete subterm (possibly a huge shared DAG)
    h = H[t]
    args = tuple(expand(G, x, depth, rng, budget) for x in A[t])
    if h >= 0: return mk(h, args)
    base, rec = G.prods[h][0], G.prods[h][1:]
    if depth <= 0 or not rec or budget[0] <= 0 or rng.random() < 0.5: p = base
    else: p = rng.choice(rec); budget[0] -= 1
    q = expand(G, p, depth - 1, rng, budget)
    return mk(H[q], A[q] + args)
def rand_small(rng):
    n = rng.randint(0, 3)
    return mk(rng.randint(0, 4), tuple(atom(rng.randint(0, 4)) for _ in range(n)))
def main():
    rng = random.Random(402)
    E = L.phase2_endings(K)[::STEP]
    tot = stuck = deep = 0; skipped = []
    for k, a, b, d in E:
        r = None
        for N0, W in [(100000, 20000), (400000, 40000), (1600000, 80000)]:
            r = L.certify(a, b, d, N0, W)
            if isinstance(r, dict) or r[0] == "HEADSTUCK": break
        if not isinstance(r, dict): skipped.append(k); continue
        G, start = r["grammar"], r["start"]
        for sdepth in [0] + [DEPTH] * SAMPLES:
            bud = [2000]
            items = [expand(G, x, sdepth, rng, bud) for x in start] + [rand_small(rng) for _ in range(rng.randint(0, 3))]
            s = L.Sim(0, 0, 0, jump=False); s.h = 0; s.stk = list(reversed(items))
            ok = True
            for _ in range(FUEL):
                if s.step() is None: ok = False; break
            tot += 1; stuck += not ok; deep += bud[0] < 2000
            if not ok: print(f"   STUCK: k = {k}, sample depth {sdepth}")
    print(f"== {len(E)} endings (every {STEP}th, k ≤ {K}); members sampled {tot}; of them with ≥ 1 recursive production: {deep}; head reduction stuck within {FUEL} steps: {stuck}; "
          f"no certificate (skipped): {skipped}")
threading.stack_size(1 << 29)
t = threading.Thread(target=main); t.start(); t.join()
