# Stage 410 library: AFFINE SELF-MAPS OF NUMERAL STATES — a symbolic {S,C} reducer whose numerals carry a
# LINEAR INDEX in three opaque variables P, Q, M plus an integer constant (N_{P−M−3} etc.), decided under a
# DOMINANCE ORDER (e.g. P ≫ M ≫ Q ≫ 1: the sign of an expression is the sign of its coefficient on the most
# dominant variable that occurs, else the sign of the constant). A head derivation under an order is a uniform
# fact "for all values sufficiently large in that order".
# RULES (exact leftmost-outermost step counts, as in stage407_symbolic.py):
#   S f g x → f x (g x)  (1)      C x y z → x z y  (1)
#   N_{e} a b → a b N_{e−1}  (2, needs e ≥ 1)      N_{e} a → C a N_{e−1}  (1, needs e ≥ 1)
#   TRIPLE COUNTDOWN MACRO: N_p N_q N_s R → S N_x N_y R with (x, y) = scT p q s decided under the order, honouring
#   ties exactly as scT (p ≤ q ⇔ sign(q − p) ≥ 0), cost scTSteps = 6·min + {0, 2, 4} (sc_triple_T, SigmaDance.lean).
#   An index whose sign is not positive under the order as a head is UNKNOWN — the run stops, never guesses.
# TERMS are hash-consed in SHeap: 0 = S, 1 = C, 2 = the generic numeral atom used only in SHAPES; every node carries
# its shape (numerals replaced by 2) and the tuple of its numeral index vectors (left to right).
# C C N_e is folded into N_{e+1} everywhere (the same {S,C} term), including at the head after a C-fire.
# LOOPS. A head state RECURS when a later state has the shape of an earlier one (or its first k arguments do: a
# head-prefix repetition with extra arguments). The SELF-MAP of such a recurrence is read off in GENERIC COORDINATES:
# the earlier state is re-run with a fresh variable u_k for every numeral occurrence (the decisions still come from
# the original expressions under the order, so the derivation stays valid), and every numeral of the later state is
# then a linear form in the u_k: state(u) ⟶^{cost(u)} state(A u + c) under the recorded SIDE CONDITIONS (the signs
# the derivation needed). This is strictly more general than an affine substitution of (P, Q, M), which exists only
# when the loop state has ≤ 3 independent index expressions; that substitution σ is also solved for and reported.
# Index vectors: width 4 = (P, Q, M, const) in the primary run; in a generic re-run width 4 + K + 1 =
# (P, Q, M, c_orig, u_1..u_K, c_gen) — the original expression (used for every decision) and the generic form carry
# SEPARATE constants (a generic coordinate standing for Q + 1 must not inherit the + 1).
import sys
from fractions import Fraction
sys.setrecursionlimit(100000)
VARS = ('P', 'Q', 'M')

def ladd(a, b): return tuple(x + y for x, y in zip(a, b))
def lsub(a, b): return tuple(x - y for x, y in zip(a, b))
def lscale(k, a): return tuple(k * x for x in a)
def lconst(k, W=4): return (0, 0, 0, k) if W == 4 else (0, 0, 0, k) + (0,) * (W - 5) + (k,)
def lunit(i, W=4): return tuple(1 if j == i else 0 for j in range(W))
def gen_part(e):
    """the generic form (u_1..u_K, c_gen) of a generic-heap index vector; identity on primary vectors"""
    return e if len(e) == 4 else e[4:]
def orig_part(e): return e[:4]
def gshow(g): return lshow(g, [f"u{k + 1}" for k in range(len(g) - 1)])
def lshow(e, nm=None):
    """primary vector (width 4): in P, Q, M; generic form (width K + 1): in u_1..u_K"""
    if nm is None: nm = list(VARS) if len(e) == 4 else [f"u{k + 1}" for k in range(len(e) - 1)]
    parts = []
    for i in range(len(e) - 1):
        c = e[i]
        if c == 0: continue
        if c == 1: parts.append(('+' if parts else '') + nm[i])
        elif c == -1: parts.append('-' + nm[i])
        else: parts.append(('+' if parts and c > 0 else '') + f"{c}{nm[i]}")
    if e[-1] or not parts: parts.append(('+' if parts and e[-1] > 0 else '') + str(e[-1]))
    return ''.join(parts)
def leval(e, vals):
    """vals: list of variable values (length W − 1)"""
    return sum(c * v for c, v in zip(e, vals)) + e[-1]
def lsign(e, order):
    """order: tuple of variable indices (among 0, 1, 2), most dominant first; decided on the ORIGINAL expression
    (P, Q, M, c_orig) — generic coordinates are bookkeeping only"""
    for i in order:
        if e[i]: return 1 if e[i] > 0 else -1
    return (e[3] > 0) - (e[3] < 0)
def order_name(order): return ' >> '.join(VARS[i] for i in order) + ' >> 1'

class Unknown(Exception): pass

def scT_sym(p, q, s, order, conds=None):
    """the triple countdown, symbolically: ((x, y), cost) with (x, y) = scT p q s, cost = scTSteps p q s.
    conds (optional list) receives the decisions as (form, 'ge0' | 'ge1') meaning form ≥ 0 / form ≥ 1."""
    def le(a, b):
        d = lsub(b, a); r = lsign(d, order) >= 0
        if conds is not None: conds.append((d, 'ge0') if r else (lsub(a, b), 'ge1'))
        return r
    W = len(p)
    if le(p, q):
        if le(p, s): return (lsub(q, p), lsub(s, p)), lscale(6, p)
        return (lsub(lsub(p, s), lconst(1, W)), lsub(lsub(q, s), lconst(1, W))), ladd(lscale(6, s), lconst(4, W))
    if le(q, s): return (lsub(s, q), lsub(lsub(p, q), lconst(1, W))), ladd(lscale(6, q), lconst(2, W))
    return (lsub(lsub(p, s), lconst(1, W)), lsub(lsub(q, s), lconst(1, W))), ladd(lscale(6, s), lconst(4, W))

class SHeap:
    """hash-consed symbolic terms of index width W. kind: 'S', 'C', 'N' (generic shape numeral), 'n' (numeral,
    index E), '@' (app)"""
    def __init__(self, W=4):
        self.W = W; self.generic = W > 4; self.conds = None   # generic heaps record equality side conditions here
        self.kind = ['S', 'C', 'N']; self.L = [-1, -1, -1]; self.R = [-1, -1, -1]; self.E = [None, None, None]
        self.SZ = [1, 1, 1]; self.SH = [0, 1, 2]; self.VEC = [(), (), ()]
        self.ntab = {}; self.atab = {}
        self.ZERO = lconst(0, W); self.ONE = lconst(1, W); self.TWO = lconst(2, W)
        self.CC = -1; self.CC = self.app(1, 1)
    def num(self, e):
        if e == self.ZERO: return 0
        if self.generic and e[3] == 0 and not any(e[:3]):
            # the ORIGINAL expression is exactly 0: the primary run folded this numeral to S = N_0, so the generic
            # form must vanish too — an equality side condition of the generic round
            if self.conds is not None: self.conds.append((e, 'eq0'))
            return 0
        i = self.ntab.get(e)
        if i is None:
            i = len(self.kind); self.ntab[e] = i
            self.kind.append('n'); self.L.append(-1); self.R.append(-1); self.E.append(e)
            self.SZ.append(1); self.SH.append(2); self.VEC.append((e,))
        return i
    def app(self, f, x):
        if f == self.CC:
            if x == 0: return self.num(self.ONE)
            if self.kind[x] == 'n': return self.num(ladd(self.E[x], self.ONE))
        key = (f, x); i = self.atab.get(key)
        if i is None:
            selfshape = self.SH[f] == f and self.SH[x] == x
            sh = None if selfshape else self.app(self.SH[f], self.SH[x])   # before allocating i (arrays stay aligned)
            i = len(self.kind); self.atab[key] = i
            self.kind.append('@'); self.L.append(f); self.R.append(x); self.E.append(None)
            self.SZ.append(self.SZ[f] + self.SZ[x])
            self.SH.append(i if selfshape else sh)
            self.VEC.append(self.VEC[f] + self.VEC[x])
        return i
    def ap(self, *xs):
        t = xs[0]
        for x in xs[1:]: t = self.app(t, x)
        return t
    def spine(self, t):
        args = []
        while self.kind[t] == '@': args.append(self.R[t]); t = self.L[t]
        args.reverse(); return t, args
    def fold(self, h, args):
        """C C N_e R = N_{e+1} R at the head"""
        if h == 1 and len(args) >= 2 and args[0] == 1 and (args[1] == 0 or self.kind[args[1]] == 'n'):
            e = self.ZERO if args[1] == 0 else self.E[args[1]]
            return self.num(ladd(e, self.ONE)), args[2:]
        return h, args
    def from_tree(self, t):
        """stage407_lib tree (nested pairs over 'S', 'C', hole names 'P', 'Q', 'M') → term"""
        if isinstance(t, tuple): return self.app(self.from_tree(t[0]), self.from_tree(t[1]))
        if t == 'S': return 0
        if t == 'C': return 1
        return self.num(lunit(VARS.index(t), self.W))
    def show(self, t, numfmt=None):
        k = self.kind[t]
        if k == 'S': return 'S'
        if k == 'C': return 'C'
        if k == 'N': return 'N'
        if k == 'n': return (numfmt or (lambda e: 'N[' + (gshow(e[4:]) if self.generic else lshow(e)) + ']'))(self.E[t])
        h, args = self.spine(t)
        return ' '.join([self.show(h, numfmt)] + [('(' + self.show(a, numfmt) + ')') if self.kind[a] == '@' else self.show(a, numfmt) for a in args])
    def show_state(self, h, args, numfmt=None):
        return self.show(self.ap(h, *args), numfmt)
    def to_concrete(self, t, hpc, vals):
        """instantiate into a stage407_lib Heap: vals = [P, Q, M] for a primary heap, [u_1..u_K] for a generic one;
        every index must be ≥ 0 under vals"""
        k = self.kind[t]
        if k == 'S': return 0
        if k == 'C': return 1
        if k == 'n':
            j = leval(gen_part(self.E[t]), vals)
            if j < 0: raise ValueError(f"negative index {lshow(self.E[t])} under {vals}")
            return hpc.num(j)
        if k == 'N': raise ValueError('shape atom in a term')
        return hpc.app(self.to_concrete(self.L[t], hpc, vals), self.to_concrete(self.R[t], hpc, vals))
    def transfer(self, t, hp2, numeral_map):
        """copy a term into heap hp2, replacing numeral k (left-to-right occurrence counter) via numeral_map(k, e)"""
        counter = [0]
        def go(u):
            k = self.kind[u]
            if k == 'S': return 0
            if k == 'C': return 1
            if k == 'n':
                e = numeral_map(counter[0], self.E[u]); counter[0] += 1; return hp2.num(e)
            return hp2.app(go(self.L[u]), go(self.R[u]))
        return go(t)

def head_step(hp, h, args, order, conds=None):
    """one head step (or one triple-countdown macro step): (h, args, cost) or None if head-normal.
    conds (optional list) receives the sign decisions as (form, 'ge0' | 'ge1')."""
    kind = hp.kind
    if h == 0:
        if len(args) < 3: return None
        f, g, x = args[0], args[1], args[2]
        nh, na = hp.spine(f); na.append(x); na.append(hp.app(g, x)); na.extend(args[3:])
        return nh, na, hp.ONE
    if h == 1:
        if len(args) < 3: return None
        x, y, z = args[0], args[1], args[2]
        nh, na = hp.spine(x); na.append(z); na.append(y); na.extend(args[3:])
        return nh, na, hp.ONE
    if kind[h] == 'n':
        if not args: return None
        e = hp.E[h]
        if lsign(e, order) <= 0: raise Unknown(f"N[{lshow(e)}] as a head under {order_name(order)}")
        if conds is not None: conds.append((e, 'ge1'))
        if len(args) >= 2 and kind[args[0]] == 'n' and kind[args[1]] == 'n':
            (x, y), cost = scT_sym(e, hp.E[args[0]], hp.E[args[1]], order, conds)
            for z in (x, y):
                if lsign(z, order) < 0: raise Unknown(f"negative countdown result {lshow(z)}")
            return 0, [hp.num(x), hp.num(y)] + args[2:], cost
        n1 = hp.num(lsub(e, hp.ONE))
        if len(args) >= 2:
            nh, na = hp.spine(args[0]); na.append(args[1]); na.append(n1); na.extend(args[2:])
            return nh, na, hp.TWO
        return 1, [args[0], n1], hp.ONE
    return None

# ---------------- affine substitution of the original variables (when it exists) ----------------
def solve_subst(evecs, lvecs):
    """σ = I + D on (P, Q, M) with e_i ∘ σ = l_i for all i (vectors of width 4); free directions identity.
    Returns (sigma rows of Fractions, free_dims) or None if inconsistent."""
    n = len(evecs)
    if n != len(lvecs): return None
    rows = [[Fraction(evecs[i][v]) for v in range(3)] + [Fraction(lvecs[i][c] - evecs[i][c]) for c in range(4)] for i in range(n)]
    piv = []; r = 0
    for c in range(3):
        pr = next((i for i in range(r, n) if rows[i][c] != 0), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]; rows[r] = [x / pv for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    for i in range(r, n):
        if any(rows[i][3 + c] != 0 for c in range(4)): return None
    D = [[Fraction(0)] * 4 for _ in range(3)]
    for k, c in enumerate(piv): D[c] = rows[k][3:7]
    sigma = tuple(tuple(D[v][c] + (1 if c == v else 0) for c in range(4)) for v in range(3))
    return sigma, 3 - len(piv)
def sigma_show(sigma, present=(True, True, True)):
    out = []
    for v in range(3):
        if not present[v]: continue
        row = sigma[v]
        if all(x.denominator == 1 for x in row): s = lshow(tuple(int(x) for x in row))
        else: s = ' + '.join(f"{row[c]}{VARS[c]}" for c in range(3) if row[c]) + f" + {row[3]}"
        out.append(f"{VARS[v]} -> {s}")
    return ', '.join(out)

# ---------------- generic self-maps ----------------
def map_flags(A):
    """A: list of K rows, each a tuple of K coefficients + const (the generic map u ↦ A u + c).
    'identity'; 'refill' = a fixed coordinate (row k = e_k, const 0) with a nonzero coefficient in another row;
    'offdiag' = any nonzero off-diagonal coefficient; 'reset' = a row with no coordinate at all; 'diag' otherwise.
    Also returns the inert coordinates (fixed, mentioned by nobody else)."""
    K = len(A)
    fixed = [all(A[k][c] == (1 if c == k else 0) for c in range(K + 1)) for k in range(K)]
    if all(fixed): return {'identity'}, list(range(K))
    flags = set(); mentioned = [False] * K
    for k in range(K):
        for c in range(K):
            if c != k and A[k][c] != 0:
                flags.add('offdiag'); mentioned[c] = True
                if fixed[c]: flags.add('refill')
        if all(A[k][c] == 0 for c in range(K)): flags.add('reset')
    if not flags: flags.add('diag')
    inert = [k for k in range(K) if fixed[k] and not mentioned[k]]
    return flags, inert
def reduce_map(A, inert):
    keep = [k for k in range(len(A)) if k not in inert]
    return tuple(tuple(A[k][c] for c in keep) + (A[k][-1],) for k in keep), keep
def map_show(A, keep=None, nm=None):
    K = len(A); keep = keep if keep is not None else list(range(K))
    nm = nm or [f"u{k + 1}" for k in keep]
    out = []
    for r, k in enumerate(keep):
        row = A[r] if len(A) == len(keep) else A[k]
        out.append(f"{nm[r]} -> {lshow(tuple(row), nm)}")
    return ', '.join(out)

def generic_round(hp, state_i, nsteps, k_args, order):
    """re-run the earlier state (h, args) with a fresh generic variable per numeral occurrence for nsteps head steps;
    returns dict(A=rows (K+1 wide: coefficients on u_1..u_K and const), cost=generic cost form (K+1 wide),
    conds=[(form K+1 wide, 'ge0'|'ge1')], K, orig=[original index expressions of the u_k], hp2, states)
    or None if the re-run does not reproduce the shape (it always should)."""
    h, args = state_i
    t = hp.ap(h, *args)
    K = len(hp.VEC[t]); W = 4 + K + 1
    hp2 = SHeap(W); conds = []; hp2.conds = conds
    orig = list(hp.VEC[t])
    def nm(k, e): return tuple(e[:4]) + tuple(1 if j == k else 0 for j in range(K)) + (0,)
    t2 = hp.transfer(t, hp2, nm)
    h2, args2 = hp2.spine(t2); h2, args2 = hp2.fold(h2, args2)
    cost = hp2.ZERO; states = [(h2, tuple(args2), cost)]
    for _ in range(nsteps):
        r = head_step(hp2, h2, args2, order, conds)
        if r is None: return None
        h2, args2, c = r; h2, args2 = hp2.fold(h2, args2); cost = ladd(cost, c); states.append((h2, tuple(args2), cost))
    # the later state's prefix with k_args args
    later = hp2.ap(h2, *args2[:k_args])
    if hp2.SH[later] != hp2.SH[hp.transfer(t, hp2, nm)]: return None
    lv = hp2.VEC[later]
    if len(lv) != K: return None
    A = [gen_part(e) for e in lv]
    # dedupe conditions
    seen = set(); cl = []
    for f, rel in conds:
        g = gen_part(f)
        if (g, rel) in seen: continue
        seen.add((g, rel)); cl.append((g, rel))
    return dict(A=A, cost=gen_part(cost), conds=cl, K=K, orig=orig, hp2=hp2, states=states, later=later)

# ---------------- head run with recurrence detection ----------------
def head_run(hp, h, args, order, budget=400, maxsize=400, max_events=4, extra_periods=2):
    """head reduction from (h, args) under the order with shape-recurrence events: an event fires when a shape
    (full state, or a prefix of the current state's arguments) has its SECOND occurrence, (i, j); after an event
    the run continues in confirm mode (the shapes of the period must repeat once more) — a confirmed cycle stops the
    run. Returns dict(fate ∈ {'LOOP', 'HNF', 'UNK', 'CAP'}, steps, states, events=[(i, j, k_args, extra, confirmed)]).
    Every event's generic self-map is computed afterwards by generic_round (see analyze_events)."""
    SH, VEC, SZ = hp.SH, hp.VEC, hp.SZ
    h, args = hp.fold(h, args)
    first = {}; states = []; shapes = []; cost = hp.ZERO; steps = 0; events = []
    confirm = None   # (i, j, p, t): expecting shapes[i + t] at index j + t for t < p
    tail = None      # after a confirmed cycle: number of further steps to record (two more periods, for composite maps)
    while True:
        shs = [SH[h]]
        for a in args: shs.append(SH[a])
        key = tuple(shs); n = len(args); idx = len(states)
        states.append((h, tuple(args), cost)); shapes.append(key)
        if tail is not None:
            if tail <= 0: return dict(fate='LOOP', steps=steps, states=states, events=events)
            tail -= 1
        elif confirm is not None:
            i, j, p, t = confirm
            if shapes[i + t] == key or (len(shapes[i + t]) <= len(key) and shapes[i + t] == key[:len(shapes[i + t])]):
                t += 1
                if t >= p:
                    events[-1] = events[-1][:4] + (True,)
                    confirm = None; tail = extra_periods * p - 1
                else: confirm = (i, j, p, t)
            else: confirm = None
        if tail is None and confirm is None and len(events) < max_events:
            hit = None
            for k in range(n, -1, -1):
                pk = key[:k + 1]
                i = first.get(pk)
                if i is not None and i < idx:
                    hit = (i, idx, k, n - k, False); break
            if hit is not None and not any(ev[0] == hit[0] for ev in events):
                events.append(hit); confirm = (hit[0], idx, idx - hit[0], 1)
        if key not in first: first[key] = idx
        if steps >= budget + (0 if tail is None else 4 * (events[-1][1] - events[-1][0])):
            return dict(fate='LOOP' if events else 'CAP', steps=steps, states=states, events=events)
        size = SZ[h] + sum(SZ[a] for a in args)
        if size > maxsize * (1 if tail is None else 3): return dict(fate='LOOP' if events else 'CAP', steps=steps, states=states, events=events, size=size)
        try: r = head_step(hp, h, args, order)
        except Unknown as ex: return dict(fate='LOOP' if events else 'UNK', steps=steps, states=states, events=events, why=str(ex))
        if r is None: return dict(fate='LOOP' if events else 'HNF', steps=steps, states=states, events=events, h=h, args=args)
        h, args, c = r; h, args = hp.fold(h, args); cost = ladd(cost, c); steps += 1

def analyze_events(hp, r, order, spans=(1, 2, 3)):
    """compute the generic self-map of every event of a head_run result; returns a list of dicts. For a confirmed
    event (i, j) with period p = j − i the composite rounds over 2p and 3p steps are computed too (d['spans'][m]),
    since a round that needs a tie may take another scT branch the next time round (piecewise-affine dynamics)."""
    out = []
    for (i, j, k, extra, confirmed) in r.get('events', []):
        hi, ai, ci = r['states'][i]; hj, aj, cj = r['states'][j]
        g = generic_round(hp, (hi, list(ai)), j - i, k, order)
        d = dict(i=i, j=j, k_args=k, extra=extra, confirmed=confirmed, dcost=lsub(cj, ci), spans={})
        if g is None: d['error'] = 'generic re-run failed'; out.append(d); continue
        flags, inert = map_flags(g['A'])
        red, keep = reduce_map(g['A'], inert)
        d.update(A=g['A'], K=g['K'], orig=g['orig'], flags=flags, inert=inert, reduced=red, keep=keep, gcost=g['cost'],
                 conds=g['conds'], hp2=g['hp2'], gstates=g['states'])
        d['spans'][1] = dict(A=g['A'], conds=g['conds'], gcost=g['cost'], hp2=g['hp2'], gstates=g['states'])
        if confirmed:
            p = j - i
            for m in spans:
                if m == 1 or i + m * p >= len(r['states']): continue
                gm = generic_round(hp, (hi, list(ai)), m * p, k, order)
                if gm is not None: d['spans'][m] = dict(A=gm['A'], conds=gm['conds'], gcost=gm['cost'], hp2=gm['hp2'], gstates=gm['states'])
        # the original-variable substitution, when it exists
        ev = [orig_part(e) for e in hp.VEC[hp.ap(hi, *ai)]]
        lv = [orig_part(e) for e in hp.VEC[hp.ap(hj, *aj[:k])]]
        sol = solve_subst(ev, lv)
        d['sigma'] = sol[0] if sol else None; d['sigma_free'] = sol[1] if sol else None
        out.append(d)
    return out

def classify(hp, t, order, budget=400, maxsize=400):
    """full classification: head run; when the head is normal, the arguments are run in turn (sharing the budget).
    fate ∈ {'NF', 'LOOP', 'UNK', 'CAP'}; a LOOP found inside an argument of a head-normal term carries where='sub'."""
    todo = [t]; left = budget; worst = None
    while todo:
        u = todo.pop()
        if hp.kind[u] != '@': continue
        h, args = hp.spine(u)
        r = head_run(hp, h, args, order, left, maxsize)
        left -= r['steps']
        if r['fate'] == 'LOOP':
            r['where'] = 'head' if u == t else 'sub'; r['term'] = u; return r
        if r['fate'] in ('UNK', 'CAP'):
            if worst is None or (r['fate'] == 'UNK' and worst['fate'] == 'CAP'): worst = r
            continue
        for a in r['args']: todo.append(a)
    return worst if worst is not None else dict(fate='NF', steps=budget - left)

# ---------------- concrete verification ----------------
def concrete_head_run(hpc, t, nsteps):
    """n leftmost-outermost head steps on a stage407_lib Heap term; returns the term after exactly nsteps, or None
    if the head is normal earlier"""
    L, R, app = hpc.L, hpc.R, hpc.app
    h = t; stack = []
    while h > 1: stack.append(R[h]); h = L[h]
    for n in range(nsteps):
        if len(stack) < 3: return None
        f = stack.pop(); g = stack.pop(); x = stack.pop()
        if h == 0: stack.append(app(g, x)); stack.append(x)
        else: stack.append(g); stack.append(x)
        h = f
        while h > 1: stack.append(R[h]); h = L[h]
    w = h
    for a in reversed(stack): w = app(w, a)
    return w
def strip_args(hpc, t, extra):
    """drop the last `extra` arguments of a concrete spine (a concrete numeral head is itself an application chain,
    so the spine must be cut from the end, never rebuilt from a walk to the head)"""
    for _ in range(extra): t = hpc.L[t]
    return t

def verify_event(hp, hpc, r, ev, vals):
    """numerically: from state_i instantiated at vals (P, Q, M values), exactly dcost head steps reach state_j's
    matched prefix instantiated at vals. Returns (ok, msg)."""
    hi, ai, ci = r['states'][ev['i']]; hj, aj, cj = r['states'][ev['j']]
    k = ev['k_args']
    try:
        ti = hp.to_concrete(hp.ap(hi, *ai), hpc, vals)
        tj = hp.to_concrete(hp.ap(hj, *aj[:k]), hpc, vals)
    except ValueError as ex: return None, f"values too small: {ex}"
    d = leval(ev['dcost'], vals)
    if d < 0: return False, f"negative step count {d}"
    got = concrete_head_run(hpc, ti, d)
    if got is None: return False, 'head normal before the predicted step count'
    if ev['extra']: got = strip_args(hpc, got, ev['extra'])
    return got == tj, f"{d} steps at P,Q,M={vals}"

def verify_generic(hpc, ev, uvals):
    """numerically certify the generic round: the generic state at u = uvals (which must satisfy the side
    conditions) reaches the mapped state in exactly gcost(u) head steps. Returns (ok, msg)."""
    hp2 = ev['hp2']; K = ev['K']
    for f, rel in ev['conds']:
        v = leval(f, uvals)
        if (rel == 'ge0' and v < 0) or (rel == 'ge1' and v < 1) or (rel == 'eq0' and v != 0): return None, 'side condition violated'
    h0, a0, _ = ev['gstates'][0]; hl, al, _ = ev['gstates'][-1]
    t0 = hp2.to_concrete(hp2.ap(h0, *a0), hpc, uvals)
    tgt = hp2.to_concrete(hp2.ap(hl, *al[:ev['k_args']]), hpc, uvals)
    d = leval(ev['gcost'], uvals)
    got = concrete_head_run(hpc, t0, d)
    if got is None: return False, 'head normal early'
    if ev['extra']: got = strip_args(hpc, got, ev['extra'])
    return got == tgt, f"{d} steps at u={uvals}"

def verify_path(hp, hpc, t, states, vals, idxs):
    """from the family instance at vals, the states at the given indices are reached at exactly their symbolic costs"""
    tc = hp.to_concrete(t, hpc, vals)
    for idx in idxs:
        h, args, c = states[idx]
        target = hp.to_concrete(hp.ap(h, *args), hpc, vals)
        d = leval(c, vals)
        if d < 0: return False, f"negative cost at state {idx}"
        got = concrete_head_run(hpc, tc, d)
        if got != target: return False, f"state {idx} not reached after {d} steps at {vals}"
    return True, 'ok'

def vals_for(order, present, big=(200, 24, 5)):
    """concrete values [P, Q, M] consistent with the order: most dominant ← big[0], next ← big[1], least ← big[2]"""
    vals = [0, 0, 0]; k = 0
    for i in order:
        if present[i]: vals[i] = big[k]; k += 1
    return vals
