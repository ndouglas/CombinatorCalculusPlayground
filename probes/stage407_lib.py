# Stage 407 library: THE RELATION SPECTRUM — shared engine for the stage407_* probes.
#
# Terms are {S,C} terms, hash-consed in a Heap (ids 0 = S, 1 = C, application nodes ≥ 2).
# A FAMILY is a tree over the leaves 'S', 'C' and HOLE symbols 'A', 'D' (and 'E'): each hole is filled
# by a σ₁ numeral N_j = (C C)^j S (hole A by N_a, hole D by N_d, E by N_e). A hole may occur several
# times (the Stage 405 tester N_d N_a N_d P Q uses D twice).
#
# FATE of one grid point (leftmost-outermost normalization, the normalizing strategy for CL):
#   H  a normal form was reached (with fuel);
#   N  CERTIFIED non-normalization: a later reduct of a subterm t contains an earlier snapshot of t
#      as a subterm (t ⟶⁺ D[t], in particular the head-prefix repetition t ⟶⁺ t R₁…R_k of Stage 405).
#      Then t is not SN; {S,C} is orthogonal and NON-ERASING, so WN ⇔ SN (Church/Klop conservation,
#      pinned as sc_wn_sn / scSN_of_wn_reduct), and t is a subterm of a reduct of the start term,
#      so the start term has no normal form.  Sound for any tail.
#   U  fuel or size cap exhausted — never counted as divergence.
import sys, itertools
sys.setrecursionlimit(100000)
S, C = 0, 1

class Heap:
    def __init__(self):
        self.L = [-1, -1]; self.R = [-1, -1]; self.SZ = [1, 1]; self.tab = {}; self.nums = [S]
    def app(self, a, b):
        k = (a, b); i = self.tab.get(k)
        if i is None:
            i = len(self.L); self.tab[k] = i
            self.L.append(a); self.R.append(b); self.SZ.append(self.SZ[a] + self.SZ[b])
        return i
    def num(self, j):
        CC = self.app(C, C)
        while len(self.nums) <= j: self.nums.append(self.app(CC, self.nums[-1]))
        return self.nums[j]

def normalize(hp, t, fuel, cap):
    """Leftmost-outermost normalization with the subterm-recurrence certificate.
    Returns (fate, steps). Checkpoints: every 4 steps below 256, every 16 below 4096, then 64."""
    L, R, SZ, app = hp.L, hp.R, hp.SZ, hp.app
    size = SZ[t]; steps = 0; pending = [t]
    while pending:
        h = pending.pop(); stack = []
        while h > 1: stack.append(R[h]); h = L[h]
        snaps = set(); ncp = 0
        while len(stack) >= 3:
            if steps >= fuel or size > cap: return 'U', steps
            f = stack.pop(); g = stack.pop(); x = stack.pop()
            if h == S: stack.append(app(g, x)); stack.append(x); size += SZ[x]
            else: stack.append(g); stack.append(x); size -= 1
            h = f
            while h > 1: stack.append(R[h]); h = L[h]
            steps += 1
            q = 4 if steps < 256 else 16 if steps < 4096 else 64
            if steps % q == 0 and len(stack) <= 4000:
                ncp += 1
                w = h; hit = False
                for a in reversed(stack):
                    w = app(w, a)
                    if w in snaps: hit = True; break           # head-prefix repetition
                if hit: return 'N', steps
                if snaps and ncp % 4 == 0:                       # full subterm search
                    seen = set(); todo = [w]
                    while todo:
                        v = todo.pop()
                        if v in snaps: return 'N', steps
                        if v <= 1 or v in seen: continue
                        seen.add(v); todo.append(L[v]); todo.append(R[v])
                snaps.add(w)
        for a in stack:
            if a > 1: pending.append(a)
    return 'H', steps

# ---------------- family trees ----------------
def is_closed(t):
    return isinstance(t, tuple) and is_closed(t[0]) and is_closed(t[1]) or t in ('S', 'C')
def spine(t):
    n = 0
    while isinstance(t, tuple): t = t[0]; n += 1
    return t, n
def closed_redex(t):
    h, n = spine(t); return h in ('S', 'C') and n >= 3
def count(t, x):
    return count(t[0], x) + count(t[1], x) if isinstance(t, tuple) else int(t == x)
def leaves(t): return leaves(t[0]) + leaves(t[1]) if isinstance(t, tuple) else 1
def render(t):
    if not isinstance(t, tuple): return t
    l = render(t[0]); r = render(t[1])
    return f"{l} ({r})" if isinstance(t[1], tuple) else f"{l} {r}"
def swapAD(t):
    if isinstance(t, tuple): return (swapAD(t[0]), swapAD(t[1]))
    return {'A': 'D', 'D': 'A'}.get(t, t)
def build(hp, t, env):
    if isinstance(t, tuple): return hp.app(build(hp, t[0], env), build(hp, t[1], env))
    if t == 'S': return S
    if t == 'C': return C
    return hp.num(env[t])
def from_spine(items):
    t = items[0]
    for x in items[1:]: t = (t, x)
    return t

_nf_memo = {}
def closed_normal(n):
    """closed {S,C} normal forms with exactly n leaves"""
    if n in _nf_memo: return _nf_memo[n]
    if n == 1: r = ['S', 'C']
    else:
        r = [(l, rr) for i in range(1, n) for l in closed_normal(i) for rr in closed_normal(n - i)
             if not closed_redex((l, rr))]
    _nf_memo[n] = r; return r

_gt_memo = {}
def gen_trees(n, syms):
    """trees with n leaves over S, C and hole symbols; closed subtrees are normal forms (WN is invariant
    under reducing a closed subterm, by confluence, so non-normal closed parts are redundant)."""
    key = (n, syms)
    if key in _gt_memo: return _gt_memo[key]
    if n == 1: r = ['S', 'C'] + list(syms)
    else:
        r = []
        for i in range(1, n):
            for l in gen_trees(i, syms):
                for rr in gen_trees(n - i, syms):
                    t = (l, rr)
                    if is_closed(t) and closed_redex(t): continue
                    r.append(t)
    _gt_memo[key] = r; return r

def top_active(t):
    """the whole term has a head step for every numeral value: head S/C with ≥ 3 args, or a hole head
    with ≥ 3 args (a hole head with 2 args is also kept: N_{j+1} x y ⟶² x y N_j). Terms whose head is
    stuck are products of smaller families (WN iff every argument WN) and are skipped."""
    h, n = spine(t)
    if h in ('S', 'C'): return n >= 3
    return n >= 2

# ---------------- grid evaluation ----------------
def grid(hp_holder, t, G, fuel, cap, amin=0, dmin=0, G2=None):
    """fates over a ∈ [amin, G], d ∈ [dmin, G2 or G] as a list of strings, row = d."""
    G2 = G if G2 is None else G2
    rows = []
    for d in range(dmin, G2 + 1):
        row = []
        for a in range(amin, G + 1):
            hp = hp_holder[0]
            if len(hp.L) > 150000: hp = hp_holder[0] = Heap()
            f, _ = normalize(hp, build(hp, t, {'A': a, 'D': d}), fuel, cap)
            row.append(f)
        rows.append(''.join(row))
    return rows

# ---------------- shape classifier ----------------
def classify(rows, b0=2):
    """rows[d][a] ∈ {H, N, U}. Returns (label, detail). Structure is judged on the region a, d ≥ b0
    (boundary rows a < b0 or d < b0 are reported as exceptions); U is 'unknown' (counted, and a label
    is only claimed if it fits every KNOWN point of the region; the U count is reported separately)."""
    D = len(rows); A = len(rows[0])
    pts = {(a, d): rows[d][a] for d in range(D) for a in range(A)}
    reg = {k: v for k, v in pts.items() if k[0] >= b0 and k[1] >= b0}
    nU = sum(v == 'U' for v in pts.values())
    Hs = {k for k, v in reg.items() if v == 'H'}
    known = {k: v for k, v in reg.items() if v != 'U'}
    if not Hs: return ('empty', nU)
    if len(Hs) == len(known): return ('full', nU)
    # finite in grid: all H inside the small box
    if all(a < A - 4 and d < D - 4 for (a, d) in Hs) and len(Hs) <= 12: return ('finite', sorted(Hs), nU)
    # functional dependence: H depends only on phi(a, d) = u a − v d for small (u, v)
    for (u, v) in [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2),
                   (1, -2), (2, -1), (1, 4), (4, 1)]:
        cls = {}
        ok = True
        for (a, d), f in known.items():
            key = u * a - v * d
            b = f == 'H'
            if cls.setdefault(key, b) != b: ok = False; break
        if ok:
            hk = sorted(k for k, b in cls.items() if b)
            name = {(1, 0): 'a-only', (0, 1): 'd-only', (1, 1): 'a-d', (1, -1): 'a+d'}.get((u, v), f'{u}a-{v}d')
            return (f'fn({name})', (hk[:12], len(hk), len(cls)), nU)
    # doubly periodic mod m
    for m in (2, 3, 4, 5, 6):
        cls = {}; ok = True
        for (a, d), f in known.items():
            if cls.setdefault((a % m, d % m), f == 'H') != (f == 'H'): ok = False; break
        if ok: return ('periodic', m, nU)
    # half-plane / monotone threshold: for each d, H-set of a is an interval [lo(d), ∞) or (−∞, hi(d)]
    return ('irregular', len(Hs), nU)

# ---------------- abbreviated traces (numerals shown as N_j) ----------------
def numval(hp, t):
    """j if t is the σ₁ numeral N_j = (C C)^j S, else None"""
    j = 0
    while t != S:
        if t <= 1 or hp.L[t] != hp.app(C, C): return None
        t = hp.R[t]; j += 1
    return j
def show(hp, t, depth=0, lim=12):
    j = numval(hp, t)
    if j is not None: return f"N{j}"
    if t == C: return 'C'
    args = []; h = t
    while h > 1 and numval(hp, h) is None: args.append(hp.R[h]); h = hp.L[h]
    hs = show(hp, h, depth + 1, lim) if h > 1 else ('S' if h == S else 'C')
    if depth > lim: return '…'
    parts = [hs] + [(lambda s: s if (' ' not in s) else '(' + s + ')')(show(hp, a, depth + 1, lim)) for a in reversed(args)]
    return ' '.join(parts)
def head_trace(hp, t, nsteps, every=1, filt=None):
    """head (leftmost-outermost at the root spine) reduction; yields (step, rendered state)."""
    L, R, app = hp.L, hp.R, hp.app
    h = t; stack = []
    while h > 1: stack.append(R[h]); h = L[h]
    out = []
    for n in range(nsteps + 1):
        w = h
        for a in reversed(stack): w = app(w, a)
        if n % every == 0 and (filt is None or filt(hp, h, stack)): out.append((n, show(hp, w)))
        # numeral head with ≥ 2 args stays as S/C steps anyway
        if len(stack) < 3: out.append((n, show(hp, w) + '   [head stuck]')); break
        f = stack.pop(); g = stack.pop(); x = stack.pop()
        if h == S: stack.append(app(g, x)); stack.append(x)
        else: stack.append(g); stack.append(x)
        h = f
        while h > 1: stack.append(R[h]); h = L[h]
    return out

def head_cycle(hp, t, maxsteps=20000):
    """head reduction from t; returns (i, p, k, state_i) for the first head-prefix repetition: the state after
    i + p steps equals the state after i steps applied to extra arguments, and k = number of arguments of
    state_i (the cycle reads at most these k items: it is a tail-independent head cycle). None if not found."""
    L, R, app = hp.L, hp.R, hp.app
    h = t; stack = []
    while h > 1: stack.append(R[h]); h = L[h]
    seen = {}
    for n in range(maxsteps + 1):
        w = h; pref = []
        for a in reversed(stack):
            w = app(w, a); pref.append(w)
        for k, v in enumerate(pref):
            if v in seen and k + 1 <= len(stack):
                i, kk = seen[v]
                if kk == k + 1 and n > i: return (i, n - i, kk, v)
        if w not in seen: seen[w] = (n, len(stack))
        if len(stack) < 3: return None
        f = stack.pop(); g = stack.pop(); x = stack.pop()
        if h == S: stack.append(app(g, x)); stack.append(x)
        else: stack.append(g); stack.append(x)
        h = f
        while h > 1: stack.append(R[h]); h = L[h]
    return None
