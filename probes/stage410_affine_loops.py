# Stage 410: AFFINE SELF-MAPS OF NUMERAL STATES — is there a REFILL LOOP in {S,C}?
# A refill loop is a head state σ(P, Q, M) of numerals N_P, N_Q, N_M and fixed gadgets that returns to itself with
# the stash M UNCHANGED and another counter decremented by an amount depending on M (P ↦ P − M − c): iterated it
# would compute a product (halting boundary d ≈ a·m), one rung above the Stage 408 triangular descent, whose round
# S N_P N_{P−1} N_{Q+1} R ⟶^{6Q+13} S N_{P−Q−2} N_{P−Q−3} N_Q R is SELF-METERED (the counter Q that feeds P's
# decrement is itself decremented).
# METHOD (stage410_lib.py): every family is run SYMBOLICALLY under every dominance order of its variables (P ≫ Q ≫ M
# ≫ 1, …) with the triple countdown as a macro; a LOOP is a recurrence of the head state's SHAPE (or of a prefix of
# it: a head-prefix repetition with extra arguments); its SELF-MAP is read off in GENERIC COORDINATES u_1..u_K (one per
# numeral occurrence of the earlier state, decisions taken from the original expressions, so the derivation is valid):
# state(u) ⟶^{cost(u)} state(A u + c) under recorded side conditions. Flags of a map (after dropping INERT coordinates —
# fixed and feeding nobody):
#   refill      a FIXED coordinate (u_f ↦ u_f) occurs with a nonzero coefficient in another coordinate's row
#   refill-dec  … in a row that keeps its own diagonal 1: u_k ↦ u_k − a·u_f + c — the sought multiplication loop
#   offdiag     any nonzero off-diagonal coefficient (Q0's round is such a map: u1 ↦ u1 − u3 − 1, u3 ↦ u3 − 1)
#   diag        only diagonal coefficients and constants;  reset  a row without coordinates;  identity  (exact cycle)
# The flags are also tested on A², A³ (a reset-to-stash followed by consumption shows up in a power).
# SOURCES  gen3 N: trees ≤ N leaves over S, C, P, Q, M, all three holes used, canonical hole labelling (first occurrences
#   in the order P, Q, M — the 6 orders cover every relabelling), closed subtrees normal, head active (top_active).
#   gen2 N: likewise with holes P, Q.   tmpl: spines S X1 X2 X3 [X4 [X5]], Xi a hole numeral, a closed normal form
#   ≤ 3 leaves, or a hole wrapped in a gadget ≤ 3 leaves; ≤ 9 leaves, ≥ 2 distinct holes, canonical.
# CHECKS (mode check): the triple-countdown macro against sc_triple_T on concrete values; Q0's round from the loop
#   state S N_P N_{P−1} N_{Q+1} R (must recur with P ↦ P − Q − 2, Q ↦ Q − 1 in 6Q + 13 steps); numeric verification of
#   symbolic derivations at concrete values, and of generic rounds at random points satisfying their side conditions.
# Usage: python3 probes/stage410_affine_loops.py check
#        python3 probes/stage410_affine_loops.py gen3 7 | gen2 7 | tmpl        (WORKERS=n, BUDGET=400, SIZE=400)
import sys, os, time, json, itertools, random
from poolguard import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage410_lib import *
from stage407_lib import Heap, from_spine, render, gen_trees, top_active, count, leaves, closed_normal

WORKERS = int(os.environ.get('WORKERS', '10'))
BUDGET = int(os.environ.get('BUDGET', '400')); SIZE = int(os.environ.get('SIZE', '400'))
MAXEV = int(os.environ.get('MAXEV', '4'))

# ---------------- families ----------------
def hole_order(t, acc):
    if isinstance(t, tuple): hole_order(t[0], acc); hole_order(t[1], acc)
    elif t in VARS and t not in acc: acc.append(t)
    return acc
def canonical(t, syms):
    """holes first occur (left to right) in the order of syms"""
    return hole_order(t, []) == list(syms[:len(hole_order(t, []))])
def present_of(t):
    return tuple(count(t, v) > 0 for v in VARS)
def orders_for(present):
    idx = [v for v in range(3) if present[v]]
    return list(itertools.permutations(idx))

def src_gen(maxn, syms):
    for n in range(2, maxn + 1):
        if n < 7:
            for t in gen_trees(n, syms):
                if all(count(t, v) for v in syms) and top_active(t) and canonical(t, syms): yield t
        else:
            # n = 7 lazily: the memo of gen_trees(7) over 5 symbols would be 10M trees
            for i in range(1, n):
                for l in gen_trees(i, syms):
                    for rr in gen_trees(n - i, syms):
                        t = (l, rr)
                        if all(count(t, v) for v in syms) and top_active(t) and canonical(t, syms): yield t

def wrapped(v):
    """trees with 2 or 3 leaves containing exactly one hole leaf v, the rest S/C"""
    out = []
    for a in 'SC':
        out.append((v, a)); out.append((a, v))
    for a in 'SC':
        for b in 'SC':
            for shape in range(2):
                for pos in range(3):
                    xs = [a, b]; xs.insert(pos, v)
                    t = ((xs[0], xs[1]), xs[2]) if shape == 0 else (xs[0], (xs[1], xs[2]))
                    out.append(t)
    return out
def src_tmpl():
    opts = list(VARS) + [t for n in (1, 2, 3) for t in closed_normal(n)] + [t for v in VARS for t in wrapped(v)]
    opts = list(dict.fromkeys(opts))
    byn = {n: [o for o in opts if leaves(o) == n] for n in (1, 2, 3)}
    for k in (3, 4, 5):
        for ns in itertools.product((1, 2, 3), repeat=k):
            if sum(ns) > 8: continue                      # head S + Σ|Xi| ≤ 9 leaves
            for xs in itertools.product(*[byn[n] for n in ns]):
                t = from_spine(['S'] + list(xs))
                if sum(present_of(t)) < 2: continue
                if not canonical(t, VARS): continue
                yield t

# ---------------- map census ----------------
def mat_pow(A, n):
    """A: rows of K+1 (affine); returns A^n as rows"""
    K = len(A)
    def mul(X, Y):   # X after Y: u ↦ X(Y(u))
        out = []
        for k in range(K):
            row = [0] * (K + 1)
            for c in range(K):
                if X[k][c]:
                    for d in range(K + 1): row[d] += X[k][c] * Y[c][d]
            row[K] += X[k][K]
            out.append(tuple(row))
        return out
    R = A
    for _ in range(n - 1): R = mul(A, R)
    return R
def refill_dec(A):
    K = len(A)
    fixed = [all(A[k][c] == (1 if c == k else 0) for c in range(K + 1)) for k in range(K)]
    return any(A[k][k] == 1 and A[k][f] != 0 for f in range(K) if fixed[f] for k in range(K) if k != f)
def canon_map(A):
    """reduced map up to simultaneous renaming of coordinates (brute force for K ≤ 6)"""
    K = len(A)
    if K > 6: return tuple(A)
    best = None
    for perm in itertools.permutations(range(K)):
        B = tuple(tuple(A[perm[k]][perm[c]] for c in range(K)) + (A[perm[k]][K],) for k in range(K))
        if best is None or B < best: best = B
    return best

def rref_rows(rows, ncols):
    rows = [list(r) for r in rows]; piv = []; r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]; rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return rows[:r], piv
def eq_reduce(A, conds):
    """restrict the generic map to the affine subspace cut out by the EQUALITY side conditions (ties the derivation
    needed): pivot coordinates are eliminated in favour of the free ones. Returns (A_free rows over the free
    coordinates, free indices, status) with status 'ok', 'noniter' (the image leaves the subspace: the round cannot be
    iterated as such) or 'frac' (non-integral elimination; the raw map is returned)."""
    K = len(A)
    E = [[Fraction(x) for x in f] for f, rel in conds if rel == 'eq0']
    if not E: return A, list(range(K)), 'ok'
    red, piv = rref_rows(E, K)
    free = [k for k in range(K) if k not in piv]
    subs = {}   # pivot p ↦ (coeffs over free, const)
    for row, p in zip(red, piv):
        subs[p] = ({f: -row[f] for f in free}, -row[K])
    def substitute(row):
        """a row over all K coords (+ const) → a row over the free coords (+ const)"""
        out = {f: Fraction(row[f]) for f in free}; c = Fraction(row[K])
        for p, (co, k0) in subs.items():
            if row[p]:
                for f in free: out[f] += row[p] * co[f]
                c += row[p] * k0
        return out, c
    newrows = {}
    for k in free:
        out, c = substitute(A[k]); newrows[k] = (out, c)
    status = 'ok'
    for p, (co, k0) in subs.items():
        out, c = substitute(A[p])
        want = {f: sum(co[g] * newrows[g][0][f] for g in free) for f in free}; wc = sum(co[g] * newrows[g][1] for g in free) + k0
        if any(out[f] != want[f] for f in free) or c != wc: status = 'noniter'
    rows = []
    for k in free:
        out, c = newrows[k]
        vals = [out[f] for f in free] + [c]
        if any(v.denominator != 1 for v in vals): return A, list(range(K)), 'frac'
        rows.append(tuple(int(v) for v in vals))
    return rows, free, status
def best_span(ev):
    """the first span (1, 2 or 3 periods) whose composite generic map is iterable (equalities preserved); else span 1"""
    for m in sorted(ev['spans']):
        sp = ev['spans'][m]
        if eq_reduce(sp['A'], sp['conds'])[2] == 'ok': return m, sp['A'], sp['conds'], sp['gcost']
    sp = ev['spans'][1]; return 1, sp['A'], sp['conds'], sp['gcost']
def full_flags(A, conds=()):
    A, free, status = eq_reduce(A, conds)
    flags, inert = map_flags(A)
    if status != 'ok': flags.add(status)
    red, keep = reduce_map(A, inert)
    if 'refill' in flags and refill_dec(red): flags.add('refill-dec')
    if 'identity' not in flags and len(red) <= 8:
        for n in (2, 3):
            fl, _ = map_flags(mat_pow(list(red), n))
            if 'refill' in fl: flags.add(f'refill^{n}')
            if 'refill' in fl and refill_dec(list(mat_pow(list(red), n))): flags.add(f'refill-dec^{n}')
    return flags, red, keep

def run_family(hp, t, order):
    tm = hp.from_tree(t)
    r = classify(hp, tm, order, BUDGET, SIZE)
    evs = analyze_events(hp, r, order) if r['fate'] == 'LOOP' else []
    return r, evs

def work(chunk):
    hp = SHeap(); fates = {}; maps = {}; nev = 0
    for t in chunk:
        pres = present_of(t)
        for order in orders_for(pres):
            if len(hp.kind) > 3000000: hp = SHeap()
            r, evs = run_family(hp, t, order)
            f = r['fate']
            if f == 'LOOP': f = 'LOOP' + ('c' if any(ev['confirmed'] for ev in evs) else 'u') + ('h' if r.get('where') == 'head' else 's')
            fates[f] = fates.get(f, 0) + 1
            for ev in evs:
                if 'error' in ev: fates['ERR'] = fates.get('ERR', 0) + 1; continue
                nev += 1
                span, A, conds, gcost = best_span(ev)
                flags, red, keep = full_flags(A, conds)
                key = canon_map(red)
                neq = sum(1 for f, rel in conds if rel == 'eq0')
                wit = (leaves(t), render(t), order_name(order), ev['i'], ev['j'], ev['extra'], ev['confirmed'], ev['K'],
                       [lshow(e) for e in ev['orig']], map_show(A), gshow(gcost), neq, span)
                m = maps.get(key)
                if m is None: maps[key] = [0, sorted(flags), wit, 0]
                m = maps[key]; m[0] += 1; m[3] += ev['confirmed']
                if wit[:2] < m[2][:2]: m[2] = wit
    return fates, maps, nev

def merge(tot, part):
    fates, maps, nev = part
    for k, v in fates.items(): tot['fates'][k] = tot['fates'].get(k, 0) + v
    tot['nev'] += nev
    for key, (c, flags, wit, conf) in maps.items():
        m = tot['maps'].get(key)
        if m is None: tot['maps'][key] = [c, flags, wit, conf]
        else:
            m[0] += c; m[3] += conf
            if wit[:2] < m[2][:2]: m[2] = wit

def census(src, label):
    T0 = time.time()
    fams = list(src)
    print(f"[{label}] {len(fams)} families, enumerated in {time.time() - T0:.1f} s; BUDGET={BUDGET} SIZE={SIZE} MAXEV={MAXEV} WORKERS={WORKERS}", flush=True)
    chunks = [fams[i:i + 400] for i in range(0, len(fams), 400)]
    tot = dict(fates={}, maps={}, nev=0); done = 0; T1 = time.time()
    with Pool(WORKERS) as pool:
        for part in pool.imap_unordered(work, chunks):
            merge(tot, part); done += 1
            if done % 200 == 0: print(f"  {done}/{len(chunks)} chunks, {time.time() - T1:.0f} s, fates {tot['fates']}", flush=True)
    print(f"[{label}] done in {time.time() - T1:.0f} s. family×order fates: {tot['fates']}; events {tot['nev']}; distinct reduced maps (up to renaming) {len(tot['maps'])}", flush=True)
    return tot

def report(tot, label, outjson):
    maps = tot['maps']
    byflag = {}
    for key, (c, flags, wit, conf) in maps.items():
        for f in flags: byflag[f] = byflag.get(f, 0) + 1
    print(f"[{label}] maps by flag (distinct maps): {dict(sorted(byflag.items()))}")
    cnt = {}
    for key, (c, flags, wit, conf) in maps.items():
        for f in flags: cnt[f] = cnt.get(f, 0) + c
    print(f"[{label}] events by flag: {dict(sorted(cnt.items()))}")
    def show_map(key, c, flags, wit, conf):
        K = len(key)
        return (f"  K={K} count={c} confirmed={conf} flags={flags}\n    map (canonical): {map_show(list(key))}\n"
                f"    smallest witness: {wit[1]}  [{wit[0]} leaves]  order {wit[2]}  states {wit[3]}->{wit[4]} extra={wit[5]} confirmed={wit[6]}\n"
                f"    coords: {', '.join(f'u{k + 1}={e}' for k, e in enumerate(wit[8]))}\n    witness map (span {wit[12] if len(wit) > 12 else '?'} periods): {wit[9]}   cost {wit[10]}   equalities {wit[11] if len(wit) > 11 else '?'}")
    for want in ('refill-dec', 'refill-dec^2', 'refill-dec^3', 'refill', 'refill^2', 'refill^3'):
        sel = [(key, v) for key, v in maps.items() if want in v[1]]
        print(f"\n[{label}] === maps flagged {want}: {len(sel)} distinct ===")
        for key, (c, flags, wit, conf) in sorted(sel, key=lambda kv: (kv[1][2][0], len(kv[0]), -kv[1][0]))[:60]:
            print(show_map(key, c, flags, wit, conf))
    print(f"\n[{label}] === all maps with an off-diagonal coefficient (by witness size, then count) — first 80 ===")
    sel = [(key, v) for key, v in maps.items() if 'offdiag' in v[1]]
    for key, (c, flags, wit, conf) in sorted(sel, key=lambda kv: (kv[1][2][0], len(kv[0]), -kv[1][0]))[:80]:
        print(show_map(key, c, flags, wit, conf))
    print(f"\n[{label}] === diagonal / identity / reset maps — first 40 by count ===")
    sel = [(key, v) for key, v in maps.items() if 'offdiag' not in v[1]]
    for key, (c, flags, wit, conf) in sorted(sel, key=lambda kv: (-kv[1][0], len(kv[0])))[:40]:
        print(show_map(key, c, flags, wit, conf))
    with open(outjson, 'w') as f:
        for key, (c, flags, wit, conf) in sorted(maps.items(), key=lambda kv: (-kv[1][0], len(kv[0]))):
            f.write(json.dumps(dict(map=[list(r) for r in key], count=c, confirmed=conf, flags=flags, witness=list(wit))) + '\n')
    print(f"[{label}] all distinct maps written to {outjson}")

# ---------------- coordinate-free refill test (mode analyze) ----------------
def rref(rows, ncols):
    """row-reduce a list of Fraction rows; returns (reduced rows, pivot columns)"""
    rows = [list(r) for r in rows]; piv = []; r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]; rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return rows[:r], piv
def left_null(Mrows, K):
    """basis of {φ : φ·M = 0} for M given as K rows of width n (φ has K entries)"""
    n = len(Mrows[0]) if Mrows else 0
    cols = [[Fraction(Mrows[k][j]) for k in range(K)] for j in range(n)]   # equations: Σ_k φ_k M[k][j] = 0
    red, piv = rref(cols, K)
    free = [k for k in range(K) if k not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * K; v[f] = Fraction(1)
        for row, pc in zip(red, piv): v[pc] = -row[f]
        basis.append(v)
    return basis
def invariant_refill(A):
    """A: K rows of K + 1 ints (u ↦ A_lin u + c). Returns (has_invariant, refill) where has_invariant: there is an
    affine invariant functional φ ≠ 0 (φ A_lin = φ, φ c = 0), and refill: some such φ lies in the row space of
    A_lin − I (a functional is decremented by a nonzero multiple of the invariant each round)."""
    K = len(A)
    D = [[Fraction(A[k][c] - (1 if c == k else 0)) for c in range(K)] + [Fraction(A[k][K])] for k in range(K)]  # (A_lin − I | c)
    inv = left_null(D, K)                      # φ with φ (A_lin − I) = 0 and φ c = 0
    if not inv: return False, False
    rows = [[Fraction(A[k][c] - (1 if c == k else 0)) for c in range(K)] for k in range(K)]   # row space of A_lin − I
    red, piv = rref(rows, K); rank = len(piv)
    if rank == 0: return True, False
    # some invariant lies in the row space ⇔ rank(rows ∪ inv-span) < rank + dim(inv-span) (intersection nontrivial)
    red2, piv2 = rref(rows + inv, K)
    return True, len(piv2) < rank + len(inv)
def lin_rank(rows, K):
    return len(rref([[Fraction(x) for x in r] for r in rows], K)[1])
def jordan_at_one(A):
    """sizes of the Jordan blocks of A_lin at eigenvalue 1, from the ranks of (A_lin − I)^j"""
    K = len(A)
    N = [[A[k][c] - (1 if c == k else 0) for c in range(K)] for k in range(K)]
    def mul(X, Y): return [[sum(X[i][t] * Y[t][j] for t in range(K)) for j in range(K)] for i in range(K)]
    ranks = [K]; Pw = N
    for j in range(1, K + 1):
        ranks.append(lin_rank(Pw, K)); Pw = mul(Pw, N)
    # number of blocks of size ≥ j = rank(N^{j−1}) − rank(N^j)
    ge = [ranks[j - 1] - ranks[j] for j in range(1, K + 1)]
    sizes = []
    for j in range(1, K + 1):
        cnt = ge[j - 1] - (ge[j] if j < K else 0)
        sizes += [j] * cnt
    return sorted(sizes, reverse=True)
def lin_period(A, maxn=24):
    K = len(A)
    I = [[1 if c == k else 0 for c in range(K)] for k in range(K)]
    def mul(X, Y): return [[sum(X[i][t] * Y[t][j] for t in range(K)) for j in range(K)] for i in range(K)]
    L = [[A[k][c] for c in range(K)] for k in range(K)]; Pw = L
    for n in range(1, maxn + 1):
        if Pw == I: return n
        Pw = mul(Pw, L)
    return None
def feeder_types(A):
    """for every off-diagonal coefficient A[k][f] ≠ 0: the type of the feeder's own row"""
    K = len(A); out = set()
    for k in range(K):
        for f in range(K):
            if f == k or A[k][f] == 0: continue
            row = A[f]
            if all(row[c] == (1 if c == f else 0) for c in range(K)):
                out.add('fixed' if row[K] == 0 else ('dec' if row[K] < 0 else 'inc'))
            elif sum(1 for c in range(K) if row[c]) == 1 and max(abs(x) for x in row[:K]) == 1: out.add('copy')
            else: out.add('mixed')
    return out
def analyze(files):
    for fn in files:
        n = 0; ninv = 0; nref = 0; hits = []; jord = {}; per = {}; ftypes = {}; maxblock = (0, None); nnon = 0
        for line in open(fn):
            d = json.loads(line); A = [tuple(r) for r in d['map']]; n += 1
            if 'noniter' in d['flags'] or 'frac' in d['flags']: nnon += 1; continue   # a round that cannot be iterated as such
            if len(A) > 10: continue
            js = tuple(jordan_at_one(A)); jord[js] = jord.get(js, 0) + 1
            if js and js[0] > maxblock[0]: maxblock = (js[0], d)
            pd = lin_period(A); per[pd] = per.get(pd, 0) + 1
            ft = tuple(sorted(feeder_types(A))); ftypes[ft] = ftypes.get(ft, 0) + 1
            for pw in range(1, 13):
                B = A if pw == 1 else [tuple(r) for r in mat_pow(list(A), pw)]
                has, ref = invariant_refill(B)
                if has and pw == 1: ninv += 1
                if ref: nref += 1; hits.append((pw, d)); break
        print(f"[{fn}] {n} distinct maps ({nnon} not iterable: an equality side condition is not preserved — skipped below); {ninv} with an affine-invariant functional; {nref} with an invariant inside the row space of A^k − I (k ≤ 12): the coordinate-free refill test")
        print(f"   Jordan blocks of A_lin at eigenvalue 1 (sizes, descending) → number of maps: {dict(sorted(jord.items(), key=lambda kv: -kv[1]))}")
        print(f"   period of the linear part (None = not of finite order ≤ 24) → number of maps: {dict(sorted(per.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))}")
        print(f"   feeder-row types (the own row of every coordinate that has an off-diagonal influence) → number of maps: {dict(sorted(ftypes.items(), key=lambda kv: -kv[1]))}")
        if maxblock[1] is not None:
            d = maxblock[1]; print(f"   largest Jordan block at 1: size {maxblock[0]}, e.g. {map_show([tuple(r) for r in d['map']])} | witness {d['witness'][1]} {d['witness'][2]} coords {d['witness'][8]}")
        for pw, d in hits[:40]:
            print(f"   REFILL power {pw}: map {map_show([tuple(r) for r in d['map']])} | flags {d['flags']} | count {d['count']} | witness {d['witness'][1]} [{d['witness'][0]} leaves] {d['witness'][2]} coords {d['witness'][8]} witness map {d['witness'][9]}")

# ---------------- show one family (mode show "<family>" [order]) ----------------
def parse_family(txt):
    """parse the render() syntax: items separated by spaces, parentheses for subtrees"""
    toks = txt.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def item():
        tok = toks[pos[0]]; pos[0] += 1
        if tok == '(':
            t = seq(); assert toks[pos[0]] == ')'; pos[0] += 1; return t
        return tok
    def seq():
        items = []
        while pos[0] < len(toks) and toks[pos[0]] != ')': items.append(item())
        return from_spine(items)
    return seq()
def show_family(txt, orders=None):
    t = parse_family(txt); pres = present_of(t); hpc = Heap()
    for order in (orders or orders_for(pres)):
        hp = SHeap(); r, evs = run_family(hp, t, order)
        print(f"== {render(t)} | {order_name(order)} -> {r['fate']} ({r['steps']} steps, where {r.get('where')})")
        if r['fate'] != 'LOOP':
            if r['fate'] == 'UNK': print('   ', r.get('why'))
            continue
        last = max(ev['j'] for ev in evs)
        for k, (h, a, c) in enumerate(r['states'][:last + 1]): print(f"   [{k}] {lshow(c):>12}  {hp.show_state(h, list(a))}")
        for ev in evs:
            if 'error' in ev: print('   event error', ev['error']); continue
            span, A, conds, gcost = best_span(ev)
            flags, red, keep = full_flags(A, conds)
            print(f"   event {ev['i']}->{ev['j']} extra={ev['extra']} confirmed={ev['confirmed']} dcost={lshow(ev['dcost'])}  flags={sorted(flags)}  (best span {span})")
            for m, sp in sorted(ev['spans'].items()):
                st = eq_reduce(sp['A'], sp['conds'])[2]
                print(f"     span {m}: {map_show(sp['A'])}   cost {gshow(sp['gcost'])}   [{st}; equalities {[gshow(f) + ' = 0' for f, rel in sp['conds'] if rel == 'eq0']}]")
            print('     coords: ' + ', '.join(f"u{k + 1}={lshow(e)}" for k, e in enumerate(ev['orig'])))
            print('     generic map: ' + map_show(ev['A']) + '   cost ' + gshow(ev['gcost']))
            print('     side conditions: ' + ', '.join(f"{gshow(f)} {'>= 1' if rel == 'ge1' else '>= 0' if rel == 'ge0' else '= 0'}" for f, rel in ev['conds']))
            print('     sigma(P,Q,M): ' + (sigma_show(ev['sigma'], pres) if ev['sigma'] else 'none (not an affine substitution of the original variables)'))
            has, ref = invariant_refill(red) if red else (False, False)
            print(f"     equality-reduced map (span {span}; free coords {[f'u{k + 1}' for k in eq_reduce(A, conds)[1]]}, inert dropped): {map_show(list(red)) if red else 'empty'} | Jordan@1 {jordan_at_one(red) if red else []} | invariant functional {has} | invariant refill {ref}")
            res = None
            for big in ((90, 13, 4), (400, 40, 10), (2000, 120, 25)):
                res = verify_event(hp, hpc, r, ev, vals_for(order, pres, big))
                if res[0] is not None: break
            print(f"     concrete verification: {res}")
            random.seed(0); good = 0; tries = 0
            while good < 3 and tries < 3000:
                tries += 1; u = [random.randint(0, 30) for _ in range(ev['K'])]
                g = verify_generic(hpc, ev, u)
                if g[0] is None: continue
                good += 1; print(f"     generic verification: {g}")
                if not g[0]: break

# ---------------- checks ----------------
def scT_c(p, q, s):
    if p <= q: return (q - p, s - p) if p <= s else (p - s - 1, q - s - 1)
    return (s - q, p - q - 1) if q <= s else (p - s - 1, q - s - 1)
def scTSteps_c(p, q, s):
    if p <= q: return 6 * p if p <= s else 6 * s + 4
    return 6 * q + 2 if q <= s else 6 * s + 4

def checks():
    ok = True
    def chk(name, cond, msg=''):
        nonlocal ok
        ok &= bool(cond); print(f"{'OK ' if cond else 'FAIL'} {name}: {msg}")
    hpc = Heap(); hp = SHeap()
    # (c) the triple-countdown macro reproduces sc_triple_T on concrete values (symbolic constants and symbolic variables)
    bad = 0
    for p in range(1, 8):
        for q in range(0, 8):
            for s in range(0, 8):
                t = hpc.app(hpc.app(hpc.app(hpc.app(hpc.num(p), hpc.num(q)), hpc.num(s)), 1), 0)
                x, y = scT_c(p, q, s)
                tgt = hpc.app(hpc.app(hpc.app(hpc.app(0, hpc.num(x)), hpc.num(y)), 1), 0)
                if concrete_head_run(hpc, t, scTSteps_c(p, q, s)) != tgt: bad += 1
                (xs, ys), c = scT_sym(lconst(p), lconst(q), lconst(s), (0, 1, 2))
                if (xs[-1], ys[-1], c[-1]) != (x, y, scTSteps_c(p, q, s)): bad += 1
    chk('macro-concrete', bad == 0, f"scT / scTSteps reproduce the head reduction N_p N_q N_s C S for p ≤ 7, q, s ≤ 7 (bad = {bad})")
    bad = 0; n = 0
    forms = [lunit(0), lunit(1), lunit(2), lsub(lunit(0), lunit(1)), lsub(lunit(0), lconst(1)), ladd(lunit(2), lconst(1)),
             ladd(lunit(1), lconst(2)), lsub(lsub(lunit(0), lunit(2)), lconst(2))]
    for order in itertools.permutations(range(3)):
        vals = vals_for(order, (True, True, True), (60, 11, 3))
        for p, q, s in itertools.product(forms, repeat=3):
            if lsign(p, order) <= 0: continue
            (xs, ys), c = scT_sym(p, q, s, order)
            pv, qv, sv = leval(p, vals), leval(q, vals), leval(s, vals); n += 1
            if (leval(xs, vals), leval(ys, vals), leval(c, vals)) != scT_c(pv, qv, sv) + (scTSteps_c(pv, qv, sv),): bad += 1
    chk('macro-symbolic', bad == 0, f"symbolic scT under all 6 orders agrees with concrete scT at order-consistent values ({n} triples, bad = {bad})")
    # (a) Q0's round from the loop state S N_P N_{P-1} N_{Q+1} (C C C) (S (C C))
    X0 = hp.ap(1, 1, 1); Y0 = hp.ap(0, hp.ap(1, 1))
    P, Q = lunit(0), lunit(1)
    st = hp.ap(0, hp.num(P), hp.num(lsub(P, lconst(1))), hp.num(ladd(Q, lconst(1))), X0, Y0)
    h, args = hp.spine(st); order = (0, 1, 2)
    r = head_run(hp, h, args, order, BUDGET, SIZE)
    evs = analyze_events(hp, r, order)
    ev = evs[0] if evs else None
    chk('Q0-round-found', ev is not None and ev['i'] == 0 and ev['extra'] == 0 and ev['confirmed'],
        f"loop state recurs: states {ev['i']}->{ev['j']} cost {lshow(ev['dcost'])}" if ev else 'no event')
    if ev:
        sig = ev['sigma']
        want = ((1, -1, 0, -2), (0, 1, 0, -1), (0, 0, 1, 0))
        chk('Q0-sigma', sig is not None and tuple(tuple(int(x) for x in row) for row in sig) == want and ev['dcost'] == (0, 6, 0, 13),
            f"σ = {sigma_show(sig, (True, True, False)) if sig else None}, cost {lshow(ev['dcost'])} (expected P -> P-Q-2, Q -> Q-1, 6Q+13)")
        print('    generic coords ' + ', '.join(f"u{k + 1}={lshow(e)}" for k, e in enumerate(ev['orig'])) + ' | generic map ' + map_show(ev['A']) +
              ' | cost ' + gshow(ev['gcost']) + ' | conds ' + str([(gshow(f), rel) for f, rel in ev['conds']]))
        for k, (hh, aa, cc) in enumerate(r['states'][:ev['j'] + 1]): print(f"      [{k}] {lshow(cc):>8}  {hp.show_state(hh, list(aa))}")
        chk('Q0-verify-concrete', verify_event(hp, hpc, r, ev, [40, 6, 0])[0], 'the round at P = 40, Q = 6 takes exactly 6Q+13 head steps to the predicted state')
        random.seed(0); good = 0; tries = 0
        while good < 5 and tries < 5000:
            tries += 1; u = [random.randint(0, 30) for _ in range(ev['K'])]
            res = verify_generic(hpc, ev, u)
            if res[0] is None: continue
            good += 1
            if not res[0]: chk('Q0-verify-generic', False, str(res)); break
        else: chk('Q0-verify-generic', good == 5, f"generic round verified at {good} random points satisfying the side conditions")
    # the full family Q0 = N_P N_Q N_P N_Q R: entry then the round (first recurrence is the shape of the start state)
    X0t, Y0t = (('C', 'C'), 'C'), ('S', ('C', 'C'))
    fam = from_spine(['P', 'Q', 'P', 'Q', X0t, Y0t])
    r, evs = run_family(hp, fam, (0, 1, 2))
    chk('Q0-family', r['fate'] == 'LOOP' and evs and evs[0]['confirmed'], f"{render(fam)}: {r['fate']}, first recurrence {evs[0]['i']}->{evs[0]['j']} map {map_show(evs[0]['A'])}" if evs else r['fate'])
    # (b) numeric verification of symbolic derivations on a sample of random small families (every event, every order)
    fams = [t for t in gen_trees(5, VARS) if sum(present_of(t)) >= 2 and top_active(t)]
    random.seed(3); random.shuffle(fams)
    nver = 0; bad = 0; ngen = 0; badg = 0; nskip = 0
    for t in fams[:150]:
        pres = present_of(t)
        for order in orders_for(pres):
            r, evs = run_family(hp, t, order)
            if r['fate'] != 'LOOP': continue
            for ev in evs:
                if 'error' in ev: bad += 1; continue
                res = (None, '')
                for big in ((90, 13, 4), (400, 40, 10), (2000, 120, 25)):
                    res = verify_event(hp, hpc, r, ev, vals_for(order, pres, big))
                    if res[0] is not None: break
                if res[0] is None: nskip += 1; continue
                nver += 1
                if not res[0]: bad += 1; print('   FAIL', render(t), order_name(order), ev['i'], ev['j'], res)
                tries = 0
                while tries < 300:
                    tries += 1; u = [random.randint(0, 20) for _ in range(ev['K'])]
                    g = verify_generic(hpc, ev, u)
                    if g[0] is None: continue
                    ngen += 1
                    if not g[0]: badg += 1; print('   FAIL generic', render(t), order_name(order), ev['i'], ev['j'], g)
                    break
    chk('sample-verify', bad == 0 and badg == 0, f"{nver} events of random ≤5-leaf families verified at concrete values (bad {bad}, {nskip} skipped: values too small); {ngen} generic rounds verified at random points (bad {badg})")
    print('ALL CHECKS OK' if ok else 'SOME CHECK FAILED')
    return ok

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'check': sys.exit(0 if checks() else 1)
    if mode == 'gen3': n = int(sys.argv[2]); tot = census(src_gen(n, VARS), f"gen3 ≤{n}"); report(tot, f"gen3 ≤{n}", f"probes/stage410_maps_gen3_{n}.jsonl")
    elif mode == 'gen2': n = int(sys.argv[2]); tot = census(src_gen(n, ('P', 'Q')), f"gen2 ≤{n}"); report(tot, f"gen2 ≤{n}", f"probes/stage410_maps_gen2_{n}.jsonl")
    elif mode == 'tmpl': tot = census(src_tmpl(), 'tmpl'); report(tot, 'tmpl', 'probes/stage410_maps_tmpl.jsonl')
    elif mode == 'analyze': analyze(sys.argv[2:])
    elif mode == 'show': show_family(sys.argv[2], [tuple(int(c) for c in o) for o in sys.argv[3:]] or None)
    elif mode == 'selftest':
        toy = [(1, -1, -1), (0, 1, 0)]                    # u1 -> u1 - u2 - 1, u2 -> u2 : the refill pattern
        print('toy refill', invariant_refill(toy), jordan_at_one(toy), lin_period(toy), feeder_types(toy))
        q0 = [(1, 0, -1, -1), (0, 1, -1, -1), (0, 0, 1, -1)]
        print('Q0 round ', invariant_refill(q0), jordan_at_one(q0), lin_period(q0), feeder_types(q0))
        toy2 = [(1, -1, 1, 0), (0, 1, 0, -1), (0, 0, 1, -1)]  # u1 -> u1 - (u2 - u3), u2, u3 drift together: stash = u2 - u3
        print('hidden stash', invariant_refill(toy2), jordan_at_one(toy2), lin_period(toy2), feeder_types(toy2))
        rot = [(0, -1, 1, 0), (1, -1, 0, -1), (0, 0, 1, -1)]  # the P P (Q Q) (M S) round
        print('rotation  ', invariant_refill(rot), jordan_at_one(rot), lin_period(rot), feeder_types(rot))
    elif mode == 'count':
        for n in (5, 6, 7): print('gen3', n, sum(1 for _ in src_gen(n, VARS)))
        print('gen2 7', sum(1 for _ in src_gen(7, ('P', 'Q'))))
        print('tmpl', sum(1 for _ in src_tmpl()))
