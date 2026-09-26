# Stage 399a: THE FATE SPECTRUM CENSUS. Instead of designing a machine, look for natural
# arithmetic behaviour: for every small closed {S,C} context E[·] with ONE hole and every numeral
# family N_k, compute the fate f(k) of E[N_k] for k = 0..K — HALT (with its step count h(k)) or not.
#   Rules (as SCStep in SCDecidability.lean):  S f g x → f x (g x),   C x y z → x z y.
#   Reduction: leftmost-outermost to full normal form (normalizing, so "the march halts" = "has
#   a normal form"). A hole context with the hole at the root's right/left child is the placement
#   E·N / N·E; every other hole position is the placement E[N]. All contexts with ≤ MAXLEAVES
#   leaves (the hole counts as a leaf) are enumerated, plus E·N and N·E for every closed E of
#   exactly MAXLEAVES leaves — so E·N and N·E cover all E ≤ MAXLEAVES leaves.
#   Families (all pinned in the Lean development):
#     tower   N_k = (C C)^k (C (C C C) (C C C))             scTower  (Stage 361)
#     cchain  C^k S                                         scParityReg / scIterC (Stage 158)
#     mill    scMillT k = L^k K, L x = C C (C x)            scMillT  (Stage 240, sc_mill_eternal)
#     sig2    all-σ₂ word of length k over end marker S:  σ₂ w = C (C C w)     scWord S [true]*k
#     sig1    all-σ₁ word of length k over end marker S:  σ₁ w = C C w          scWord S [false]*k
#     prefab  scChain k S = S (C ·) C nested k times       scChain  (Stage 158)
# Fates: H = normal form reached; N = CERTIFIED divergence; U = fuel or size cap exhausted.
#   (The size counter is an UPPER BOUND on the leaf count: +|x| per S fire, the consumed atom
#   is not subtracted, so the cap is conservative — it can only produce extra U, never a wrong H/N.)
#   Certificate N: at checkpoints (every 16 steps; every 64 after 1024, every 256 after 8192) of a head march, the whole march term is
#   snapshotted; if a later march term contains an earlier snapshot as a subterm (t_a →+ D[t_a]),
#   then t_a is not SN, and since {S,C} is orthogonal and NON-ERASING, WN ⇔ SN (Church/Klop
#   conservation) and subterms of WN terms are WN — so the whole term has no normal form.
#   Every U of the first pass (FUEL, CAP) is re-run with 10× fuel and 10× size cap; only the
#   survivors are reported as U. U is never counted as non-halting.
# Classes of the HALT projection of a fate vector (H vs '-' = N or U, window k = 0..K); each class
# is also tagged by its worst symbol (H: all halt; N: some certified divergence, no U; U: some U):
#   const          one symbol throughout
#   ev-const(k0)   finitely many exceptions below k0, then one symbol (tail ≥ 16)
#   ev-per(p,k0)   eventually periodic with minimal period p ≥ 2 (tail ≥ 3p, k0 ≤ 20)
#   irregular      none of the above within the window
# Step counts h(k) on the halting tail: poly(d) (d-th differences eventually constant, d ≤ 4),
#   quasi(p,d) (each residue mod p eventually polynomial of degree ≤ d), exp (ratio → const > 1),
#   irregular. INTERESTING = ev-per / irregular fate vectors, or non-poly step counts. Every
#   interesting class's smallest witnesses are re-verified with BIGFUEL/BIGCAP for all k.
# Outcomes: a class ev-per(p ≥ 2) with no U involvement that survives BIGFUEL is a natural
#   parity/residue detector; if every interesting class involves U, the spectrum is (within
#   these bounds) residue-blind and only the fuel frontier moves with k.
import sys, time, multiprocessing as mp
sys.setrecursionlimit(20000)
S, C = 0, 1
MAXLEAVES = int(sys.argv[1]) if len(sys.argv) > 1 else 8
K = int(sys.argv[2]) if len(sys.argv) > 2 else 40
FUEL, CAP = 4000, 4000
BIGFUEL, BIGCAP = 200000, 200000
WORKERS = 10

class Heap:
    """Hash-consed {S,C} terms: ids 0=S, 1=C, application nodes ≥ 2."""
    def __init__(self):
        self.L = [-1, -1]; self.R = [-1, -1]; self.SZ = [1, 1]; self.tab = {}
    def app(self, a, b):
        k = (a, b); i = self.tab.get(k)
        if i is None:
            i = len(self.L); self.tab[k] = i
            self.L.append(a); self.R.append(b); self.SZ.append(self.SZ[a] + self.SZ[b])
        return i

def normalize(hp, t, fuel, cap, Q=16):
    """Leftmost-outermost normalization; returns (fate, steps)."""
    L, R, SZ, app = hp.L, hp.R, hp.SZ, hp.app
    size = SZ[t]; steps = 0; pending = [t]
    while pending:
        h = pending.pop(); stack = []
        while h > 1: stack.append(R[h]); h = L[h]
        snaps = set()
        while len(stack) >= 3:
            if steps >= fuel or size > cap: return 'U', steps
            f = stack.pop(); g = stack.pop(); x = stack.pop()
            if h == S: stack.append(app(g, x)); stack.append(x); size += SZ[x]
            else: stack.append(g); stack.append(x)
            h = f
            while h > 1: stack.append(R[h]); h = L[h]
            steps += 1
            if steps % (Q if steps < 1024 else 4 * Q if steps < 8192 else 16 * Q) == 0 and len(stack) <= 5000:
                w = h
                for a in reversed(stack): w = app(w, a)
                if snaps:
                    seen = set(); todo = [w]
                    while todo:
                        v = todo.pop()
                        if v in snaps: return 'N', steps
                        if v <= 1 or v in seen: continue
                        seen.add(v); todo.append(L[v]); todo.append(R[v])
                snaps.add(w)
        for a in stack:          # stack[-1] is the first argument: it is popped (normalized) first
            if a > 1: pending.append(a)
    return 'H', steps

# ---- families -------------------------------------------------------------------------------
def fam_term(hp, fam, k):
    A = hp.app
    CC = A(C, C)
    if fam == 'tower':
        CCC = A(CC, C); t = A(A(C, CCC), CCC)
        for _ in range(k): t = A(CC, t)
    elif fam == 'cchain':
        t = S
        for _ in range(k): t = A(C, t)
    elif fam == 'mill':
        K9 = A(A(C, A(S, C)), A(A(S, A(A(C, S), CC)), C)); t = K9
        for _ in range(k): t = A(CC, A(C, t))
    elif fam == 'sig2':
        t = S
        for _ in range(k): t = A(C, A(CC, t))
    elif fam == 'sig1':
        t = S
        for _ in range(k): t = A(CC, t)
    elif fam == 'prefab':
        t = S
        for _ in range(k): t = A(A(S, A(C, t)), C)
    return t
FAMS = ['tower', 'cchain', 'mill', 'sig2', 'sig1', 'prefab']

# ---- contexts: nested tuples over 'S','C','H' with exactly one 'H' ---------------------------
def gen_closed(n, memo={}):
    if n in memo: return memo[n]
    r = ['S', 'C'] if n == 1 else [(l, rr) for i in range(1, n) for l in gen_closed(i) for rr in gen_closed(n - i)]
    memo[n] = r; return r
def gen_hole(n):
    if n == 1: yield 'H'; return
    for i in range(1, n):
        for l in gen_hole(i):
            for r in gen_closed(n - i): yield (l, r)
        for l in gen_closed(i):
            for r in gen_hole(n - i): yield (l, r)
def render(t):
    if isinstance(t, str): return t
    l = render(t[0]); r = render(t[1])
    return f"{l} ({r})" if isinstance(t[1], tuple) else f"{l} {r}"
def placement(ctx):
    if ctx == 'H': return 'N'
    if ctx[1] == 'H': return 'E·N'
    if ctx[0] == 'H': return 'N·E'
    return 'E[N]'
def inst(hp, ctx, nid):
    if ctx == 'H': return nid
    if ctx == 'S': return S
    if ctx == 'C': return C
    return hp.app(inst(hp, ctx[0], nid), inst(hp, ctx[1], nid))

# ---- classification -------------------------------------------------------------------------
def classify_fate(v):
    n = len(v)
    if all(x == v[0] for x in v): return ('const', v[0])
    for k0 in range(1, n - 15):
        if all(x == v[k0] for x in v[k0:]): return ('ev-const', k0, v[k0])
    for p in range(2, n // 3 + 1):
        for k0 in range(0, min(21, n - 3 * p + 1)):
            t = v[k0:]
            if all(t[i] == t[i % p] for i in range(len(t))):
                return ('ev-per', p, k0, ''.join(t[:p]))
    return ('irregular',)

def poly_deg(ys, maxd=4):
    """least d with d-th differences constant on ys (needs ≥ d+4 points)."""
    d = ys
    for deg in range(0, maxd + 1):
        if len(d) < 4: return None
        if all(x == d[0] for x in d): return deg
        d = [b - a for a, b in zip(d, d[1:])]
    return None
def classify_steps(ks, hs):
    """ks: consecutive k's of the halting tail; hs: step counts."""
    if len(hs) < 12: return ('short',)
    for k0 in range(0, 11):
        dg = poly_deg(hs[k0:])
        if dg is not None: return ('poly', dg, ks[0] + k0)
    for p in range(2, 7):
        for k0 in range(0, 11):
            degs = []
            for r in range(p):
                sub = hs[k0 + r::p]
                dg = poly_deg(sub, 3) if len(sub) >= 4 else None
                if dg is None: break
                degs.append(dg)
            else:
                return ('quasi', p, max(degs), ks[0] + k0)
    tail = hs[-10:]
    if all(x > 0 for x in tail):
        rs = [b / a for a, b in zip(tail, tail[1:])]
        if min(rs) > 1.2 and max(rs) - min(rs) < 0.1: return ('exp', round(sum(rs) / len(rs), 3))
    return ('irregular',)

def fate_vector(hp, ctx, fam, fuel, cap, bigger=True):
    fates = []; steps = []; reruns = 0
    for k in range(K + 1):
        if hp is None or len(hp.L) > 300000: hp = Heap()      # bound memory: fresh heap when big
        t = inst(hp, ctx, fam_term(hp, fam, k))
        f, s = normalize(hp, t, fuel, cap)
        if f == 'U' and bigger:
            reruns += 1; f, s = normalize(hp, t, fuel * 10, cap * 10)
        fates.append(f); steps.append(s if f == 'H' else -1)
    return ''.join(fates), steps, reruns

def analyse(fates, steps):
    # classify the HALT / NOT-HALT projection: '-' = N or U (U is only 'not seen to halt')
    fc = classify_fate(''.join('H' if x == 'H' else '-' for x in fates))
    # step class on the longest halting suffix
    i = len(fates)
    while i > 0 and fates[i - 1] == 'H': i -= 1
    sc = classify_steps(list(range(i, len(fates))), steps[i:]) if i < len(fates) else ('none',)
    return fc, sc

def interesting(fc, sc):
    return fc[0] in ('ev-per', 'irregular') or sc[0] in ('quasi', 'exp', 'irregular')

def work(ctx):
    hp = Heap(); out = []
    for fam in FAMS:
        fates, steps, reruns = fate_vector(hp, ctx, fam, FUEL, CAP)
        fc, sc = analyse(fates, steps)
        out.append((fam, fates, tuple(steps), reruns, fc, sc))
    return ctx, out

def reverify(job):
    fam, ctx = job
    f2, s2, _ = fate_vector(None, ctx, fam, BIGFUEL, BIGCAP, bigger=False)
    return f2, s2

def main():
    t0 = time.time()
    print(f"== Stage 399a fate spectrum: hole contexts ≤ {MAXLEAVES} leaves, k = 0..{K}, "
          f"families {FAMS}; fuel {FUEL}/cap {CAP}, U re-run at {10*FUEL}/{10*CAP}")
    def all_ctxs():
        for n in range(1, MAXLEAVES + 1): yield from gen_hole(n)
        for E in gen_closed(MAXLEAVES): yield (E, 'H'); yield ('H', E)   # E·N, N·E with |E| = MAXLEAVES
    ctxs = all_ctxs()
    ncx = 0; runs = 0; reruns = 0
    fatec = {}; stepc = {}; place = {}; distinct = {f: set() for f in FAMS}
    Ucount = {f: 0 for f in FAMS}; Nvec = {f: 0 for f in FAMS}
    inter = {}   # (fam, fc, sc-kind) -> [count, witnesses list (≤3) of (leaves, ctx, fates, steps)]
    def leaves(c): return 1 if isinstance(c, str) else leaves(c[0]) + leaves(c[1])
    with mp.Pool(WORKERS) as pool:
        for ctx, out in pool.imap_unordered(work, ctxs, chunksize=256):
            ncx += 1
            pl = placement(ctx)
            for fam, fates, steps, rr, fc, sc in out:
                runs += K + 1; reruns += rr
                Ucount[fam] += fates.count('U')
                if 'N' in fates: Nvec[fam] += 1
                distinct[fam].add(hash((fates, steps)))
                uf = 'U' if 'U' in fates else ('N' if 'N' in fates else 'H')
                key = (fam, fc[0], uf); fatec[key] = fatec.get(key, 0) + 1
                if fates.count('H') == len(fates):
                    key2 = (fam, sc[0] if sc[0] != 'poly' else f'poly{sc[1]}'); stepc[key2] = stepc.get(key2, 0) + 1
                place[(fam, pl, fc[0])] = place.get((fam, pl, fc[0]), 0) + 1
                if interesting(fc, sc):
                    ik = (fam, fc if fc[0] != 'ev-const' else fc[:1] + fc[2:], sc[:2] if sc[0] in ('quasi', 'exp', 'irregular') else ('-',), uf)
                    e = inter.setdefault(ik, [0, []]); e[0] += 1
                    w = (leaves(ctx), render(ctx), ctx, fates, steps)
                    e[1].append(w); e[1].sort(key=lambda x: (x[0], x[1])); del e[1][3:]
            if ncx % 50000 == 0:
                print(f"   … {ncx} contexts, {time.time()-t0:.0f}s", flush=True)
    print(f"contexts {ncx} × families {len(FAMS)} × k-values {K+1} = {runs} runs; "
          f"first-pass U re-run with 10× fuel: {reruns}; time {time.time()-t0:.0f}s")
    print("\n-- surviving U (after 10× re-run) per family, and #vectors containing a certified N:")
    for f in FAMS: print(f"   {f:7s} U runs {Ucount[f]:8d}   vectors with N {Nvec[f]:7d}   distinct (fates,steps) behaviours {len(distinct[f])}")
    print("\n-- classes of the HALT/NOT-HALT projection (family, class, worst symbol: H all halt / N some certified, no U / U some unknown): count")
    for key in sorted(fatec): print(f"   {key[0]:7s} {key[1]:10s} {key[2]} {fatec[key]:8d}")
    print("\n-- by placement (family, placement, class): count")
    for key in sorted(place): print(f"   {key[0]:7s} {key[1]:5s} {key[2]:10s} {place[key]:8d}")
    print("\n-- step-count classes of all-halting vectors (family, class): count")
    for key in sorted(stepc): print(f"   {key[0]:7s} {key[1]:10s} {stepc[key]:8d}")
    print(f"\n-- INTERESTING classes: {len(inter)} (fate ev-per/irregular, or non-polynomial steps)")
    items = sorted(inter.items(), key=lambda kv: (kv[0][0], str(kv[0][1]), str(kv[0][2])))
    for ik, (cnt, ws) in items:
        print(f"\n [{ik[0]}] halt-projection {ik[1]}  steps {ik[2]}  worst {ik[3]} — {cnt} contexts; smallest witnesses:")
        for (lv, r, ctx, fates, steps) in ws:
            print(f"    E = {r}   ({lv} leaves)")
            print(f"      fates k=0..{K}: {fates}")
            print(f"      steps: {list(steps)}")
    # re-verify the smallest witness of every interesting class with BIGFUEL/BIGCAP
    print(f"\n-- RE-VERIFICATION of each interesting class's smallest witness at fuel {BIGFUEL}, cap {BIGCAP}"
          f" (50× the first pass; 'SAME' = identical fate vector and step counts):")
    jobs = [(ik[0], ws[0][2]) for ik, (cnt, ws) in items]
    with mp.Pool(WORKERS) as pool:
        res = pool.map(reverify, jobs, chunksize=1)
    for (ik, (cnt, ws)), (f2, s2) in zip(items, res):
        lv, r, ctx, fates, steps = ws[0]
        fc2, sc2 = analyse(f2, s2)
        same = 'SAME' if (f2 == fates and tuple(s2) == tuple(steps)) else 'CHANGED'
        print(f"   [{ik[0]}] E = {r}: {f2}  {same}  class {fc2} steps {sc2}")
    print(f"\ntotal time {time.time()-t0:.0f}s")

if __name__ == '__main__':
    main()
