# Stage 402 library: the numeral calculus NC, the phase-1 map F, and the recurrence-set certifier.
#
# NC (Stage 400): atoms n ∈ ℕ stand for N_n = (C C)^n S; rules (n+1) a b → a b n, 0 a b c → a c (b c).
#   Terms are hash-consed as (head numeral, argument tuple). A spine STATE is a head numeral plus an
#   argument stack; every NC head step is 1 or 2 {S,C} leftmost-outermost (head) steps.
# Symbolic heads: negative ints are grammar nonterminals (N, possibly applied to arguments).
#
# THE RECURRENCE-SET CERTIFICATE (Endrullis–Zantema style, given by a grammar instead of an
# automaton). A config (h; s_1 … s_m) denotes the set of spine states  h t_1 … t_m r_1 … r_p  with
# t_i ∈ L(s_i) and r_1 … r_p ARBITRARY (p ≥ 0); nonterminal occurrences are read independently
# (L(N u) = {t v : t ∈ L(N), v ∈ L(u)}); L(N) is the least solution of N → p_1 | … | p_k.
# explore() computes the closure of a start config under
#   STEP   numeral head with enough known items: the NC head rule, applied symbolically (or, on
#          all-numeral items, a whole F-orbit / T-countdown at once — the hand lemmas, exact);
#   SPLIT  nonterminal head: one successor per production (head graph checked acyclic);
#   FOLD   every item subterm equal to (a production of N) applied to w is replaced by N w;
#   TRUNC  items beyond the first K are forgotten (they become part of the arbitrary tail).
# FOLD and TRUNC only enlarge denotations; SPLIT is an exact case split; STEP is exact up to the
# independence of the two copies of z in 0 x y z → x z (y z) (again an enlargement). So if the
# closure is finite and NO config ever needs an item beyond its known ones (FAIL-REST), the union
# L of all denotations is a set of NC states each of which has an NC head step to a state of L
# (split chains are finite: the production-head graph on nonterminals is checked acyclic). Every member of L therefore has an
# infinite head reduction; its {S,C} image has an infinite leftmost-outermost reduction, hence no
# normal form (standardization: LO is normalizing for CL). Equivalently: not SN, and {S,C} is
# orthogonal and NON-ERASING, so WN ⇔ SN (Church/Klop conservation) — not WN.
import sys
from collections import deque, Counter
sys.setrecursionlimit(1000000)

# ---------------- hash-consed NC terms ----------------
TAB = {}; H = []; A = []; SZ = []
def mk(h, args):
    key = (h, args)
    i = TAB.get(key)
    if i is None:
        i = len(H); TAB[key] = i; H.append(h); A.append(args)
        SZ.append(1 + sum(SZ[x] for x in args))
    return i
def atom(n): return mk(n, ())
def app(t, *xs): return mk(H[t], A[t] + xs)
def shw(t, lim=60):
    out = []; cnt = [0]
    def go(x):
        if cnt[0] > lim: return
        cnt[0] += 1
        if not A[x]: out.append(str(H[x]) if H[x] >= 0 else "N%d" % -H[x]); return
        out.append("(" + (str(H[x]) if H[x] >= 0 else "N%d" % -H[x]))
        for y in A[x]:
            out.append(" "); go(y)
            if cnt[0] > lim: out.append("…"); return
        out.append(")")
    go(t); return "".join(out)
def maxnum(t):
    seen = set(); st = [t]; mx = 0
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); mx = max(mx, H[x]); st.extend(A[x])
    return mx

# ---------------- the phase-1 map (Stage 400; hand-proved in stage402_phase2_decode.py) ----------------
def T(p, q, s):
    if p <= q and p <= s: return (q - p, s - p)
    if q < p and q <= s: return (s - q, p - q - 1)
    return (p - s - 1, q - s - 1)
def F(a, b, c, d):
    if a >= 1 and b >= 1: return T(a - 1, b - 1, c - 1) + (c - 1, d)
    if a == 0 and b >= 1: return T(b - 1, c - 1, d - 1) + (c - 1, d - 1)
    if a == 0 and b == 0: return (c, d, c - 1, d - 1)
    return (c, a - 1, c - 1, d)
def F_applies(q):   # the lemma's side conditions: c ≥ 1, and d ≥ 1 when a = 0
    return q[2] >= 1 and not (q[0] == 0 and q[3] == 0)
def ending(k):
    s = (k - 1, k - 2, k - 2, k - 3)
    while F_applies(s): s = F(*s)
    return s
def phase2_endings(K):
    out = []
    for k in range(3, K + 1):
        a, b, c, d = ending(k)
        assert c == 0, (k, a, b, c, d)
        if a >= 1 and b >= 1: out.append((k, a, b, d))
    return out

# ---------------- spine simulator (head reduction), optional F- and T-acceleration ----------------
class Sim:
    """Head reduction of  h stk[-1] stk[-2] …  (top of stack = first argument)."""
    def __init__(s, a, b, d, jump=True, c=0):
        s.h = 0; s.stk = [atom(d), atom(c), atom(b), atom(a)]; s.n = 0; s.jump = jump; s.jumps = 0; s.tjumps = 0
    def step(s):
        """One macro step; returns the number of stack items popped, or None if the head is stuck."""
        h, stk = s.h, s.stk; L = len(stk)
        if s.jump and h == 0 and L >= 4 and not A[stk[-1]] and not A[stk[-2]] and not A[stk[-3]] and not A[stk[-4]]:
            q = (H[stk[-1]], H[stk[-2]], H[stk[-3]], H[stk[-4]])
            if F_applies(q):
                while F_applies(q): q = F(*q); s.jumps += 1
                del stk[-4:]; stk.extend([atom(q[3]), atom(q[2]), atom(q[1]), atom(q[0])]); s.n += 1
                return 4
        if s.jump and h > 0 and L >= 2 and not A[stk[-1]] and not A[stk[-2]]:
            # T lemma: p q s R ⟶* 0 u v R with (u, v) = T(p, q, s)   (p ≥ 1; rotations only)
            u, v = T(h, H[stk[-1]], H[stk[-2]])
            del stk[-2:]; stk.append(atom(v)); stk.append(atom(u)); s.h = 0; s.n += 1; s.tjumps += 1
            return 2
        if h > 0 and L >= 2:
            x = stk.pop(); y = stk.pop(); stk.append(atom(h - 1)); stk.append(y)
            stk.extend(reversed(A[x])); s.h = H[x]; s.n += 1; return 2
        if h == 0 and L >= 3:
            x = stk.pop(); y = stk.pop(); z = stk.pop(); stk.append(app(y, z)); stk.append(z)
            stk.extend(reversed(A[x])); s.h = H[x]; s.n += 1; return 3
        return None
    def term(s): return mk(s.h, tuple(reversed(s.stk)))

# ---------------- full normalization (leftmost-outermost), for halting ----------------
class Budget(Exception): pass
def nf_full(t, fuel, maxstack=100000):
    memo = {}
    def go(t):
        if t in memo: return memo[t]
        s = Sim(0, 0, 0, jump=False); s.h = H[t]; s.stk = list(reversed(A[t]))
        while True:
            if s.step() is None: break
            fuel[0] -= 1
            if fuel[0] < 0 or len(s.stk) > maxstack: raise Budget()
        r = mk(s.h, tuple(go(x) for x in reversed(s.stk)))
        memo[t] = r; return r
    return go(t)
def phase2_fate(a, b, d, fuel):
    try:
        r = nf_full(mk(0, (atom(a), atom(b), atom(0), atom(d))), [fuel]); return ("HALT", SZ[r], r)
    except (Budget, RecursionError):
        return ("UNKNOWN", 0, None)

# ---------------- grammar + recurrence-set exploration ----------------
class Grammar:
    def __init__(s): s.prods = {}
    def new(s):
        N = -(len(s.prods) + 1); s.prods[N] = []; return N
def make_folder(G):
    memo = {}; idx = {}
    for N, ps in G.prods.items():
        for p in ps: idx.setdefault(H[p], []).append((N, p))
    def fold(t):
        r = memo.get(t)
        if r is not None: return r
        t2 = mk(H[t], tuple(fold(x) for x in A[t])) if A[t] else t
        for N, p in idx.get(H[t2], ()):
            k = len(A[p])
            if A[t2][:k] == A[p]:
                t2 = mk(N, A[t2][k:]); break
        memo[t] = t2; return t2
    return fold
def explore(G, start_head, start_items, K, cap=200000, accel=True):
    """accel: also jump by the F lemma (head 0, four numeral items, F applies: to the orbit's end)
    and the T lemma (numeral head ≥ 1, two numeral items) — exact multi-step head reductions."""
    isnum = lambda x: not A[x] and H[x] >= 0
    # split chains must be finite: the "production head" graph on nonterminals must be acyclic
    succ_nt = {N: {H[p] for p in ps if H[p] < 0} for N, ps in G.prods.items()}
    state = {}
    def cyclic(N):
        if state.get(N) == 1: return True
        if state.get(N) == 2: return False
        state[N] = 1
        if any(cyclic(M) for M in succ_nt[N]): return True
        state[N] = 2; return False
    if any(cyclic(N) for N in G.prods): return ("FAIL-NTCYCLE", None, 0)
    fold = make_folder(G)
    def norm(h, items): return (h, tuple(fold(x) for x in items[:K]))
    start = norm(start_head, start_items)
    seen = {start}; q = deque([start])
    while q:
        h, items = q.popleft(); succ = []
        if h >= 0:
            if len(items) < (2 if h > 0 else 3): return ("FAIL-REST", (h, items), len(seen))
            if accel and h == 0 and len(items) >= 4 and all(isnum(x) for x in items[:4]) \
                    and F_applies(tuple(H[x] for x in items[:4])):
                qd = tuple(H[x] for x in items[:4])
                while F_applies(qd): qd = F(*qd)
                succ.append(norm(0, tuple(atom(v) for v in qd) + items[4:]))
            elif accel and h > 0 and isnum(items[0]) and isnum(items[1]):
                u, v = T(h, H[items[0]], H[items[1]])
                succ.append(norm(0, (atom(u), atom(v)) + items[2:]))
            elif h > 0:
                x, y = items[0], items[1]; newitems = A[x] + (y, atom(h - 1)) + items[2:]
                succ.append(norm(H[x], newitems))
            else:
                x, y, z = items[0], items[1], items[2]; newitems = A[x] + (z, app(y, z)) + items[3:]
                succ.append(norm(H[x], newitems))
        else:
            for p in G.prods[h]: succ.append(norm(H[p], A[p] + items))
        for s2 in succ:
            if s2 not in seen:
                seen.add(s2); q.append(s2)
                if len(seen) > cap: return ("FAIL-CAP", None, len(seen))
    return ("OK", seen, len(seen))

# ---------------- grammar inference from marker visits ----------------
VBASE = -100000
def var(s): return mk(VBASE - s, ())
def abstract(t, subs, memo):
    """Replace every occurrence (also as a spine prefix) of a substitutable item by its variable."""
    if t in subs: return subs[t]
    if t in memo: return memo[t]
    if not A[t]: r = t
    else:
        h, args = H[t], A[t]; r = None
        for k in range(len(args) - 1, -1, -1):
            pid = TAB.get((h, args[:k]))
            if pid is not None and pid in subs:
                v = subs[pid]; r = mk(H[v], tuple(abstract(x, subs, memo) for x in args[k:])); break
        if r is None: r = mk(h, tuple(abstract(x, subs, memo) for x in args))
    memo[t] = r; return r
KSET = ('D', 'D+1', 'D+2', 'D+4', '2D')
def _K(tag, D): return {'D': D, 'D+1': D + 1, 'D+2': D + 2, 'D+4': D + 4, '2D': 2 * D}[tag]
def try_stride(marks, st, nmark, cap, budget):
    sub = []
    for j in range(0, nmark * st + 1, st):
        m = dict(marks[j])
        lows = [marks[t]['low'] for t in range(j, min(j + st, len(marks) - 1))]
        if lows: m['low'] = min(lows)
        sub.append(m)
    D = max(2, max(m['L'] - m['low'] for m in sub[:-1]))
    if any(D > len(m['stk']) for m in sub): return ("DEEP", D)
    items = [tuple(reversed(m['stk'][-D:])) for m in sub]          # items[j][0] = first argument
    isconst = [all(items[j][r] == items[1][r] for j in range(1, len(items))) for r in range(D)]
    ctx = {}
    for r in range(D):
        if isconst[r]: continue
        cs = set()
        for j in range(1, len(items) - 1):
            prev, nxt = items[j], items[j + 1]; subs = {}
            for si in sorted(range(D), key=lambda q: -SZ[prev[q]]):
                if not isconst[si]: subs.setdefault(prev[si], var(si))
            cs.add(abstract(nxt[r], subs, {}))
        if len(cs) != 1: return ("NOCTX", r, len(cs), D)
        ctx[r] = cs.pop()
    G = Grammar(); Ys = {r: G.new() for r in ctx}
    j0 = 1; imemo = {}
    def inst(t):
        r = imemo.get(t)
        if r is not None: return r
        h = H[t]
        if h <= VBASE:
            si = VBASE - h; rest = tuple(inst(x) for x in A[t])
            r = mk(Ys[si], rest) if si in Ys else app(items[j0][si], *rest)
        else:
            r = mk(h, tuple(inst(x) for x in A[t])) if A[t] else t
        imemo[t] = r; return r
    for r, N in Ys.items(): G.prods[N] = [items[j0][r], inst(ctx[r])]
    start = tuple(mk(Ys[r], ()) if r in Ys else items[j0][r] for r in range(D))
    tried = []
    for tag in KSET:
        K = _K(tag, D)
        if budget[0] <= 0: return ("BUDGET",)
        budget[0] -= 1
        res = explore(G, 0, start, K, cap=cap)
        tried.append((K, res[0], res[2]))
        if res[0] in ("FAIL-CAP", "FAIL-NTCYCLE"): break     # a larger K only grows the closure
        if res[0] == "OK":
            return {"status": "OK", "K": K, "D": D, "nt": len(Ys), "configs": res[2], "n_marker": sub[j0]['n'],
                    "grammar": G, "start": start, "stride": st}
    return ("EXPLOREFAIL", D, tried)
def try_marker(s, m1, m2, nmark, cap, strides, maxsteps=300000, budget=40):
    need = nmark * max(strides) + max(strides) + 1
    marks = []; low = None; t0 = s.n
    while len(marks) < need and s.n - t0 < maxsteps:
        if s.h == 0 and len(s.stk) >= 2 and s.stk[-1] == m1 and s.stk[-2] == m2:
            if marks: marks[-1]['low'] = low
            marks.append({'n': s.n, 'L': len(s.stk), 'stk': list(s.stk[-400:])}); low = len(s.stk)
        L = len(s.stk); p = s.step()
        if p is None: return ("HEADSTUCK", s.n)
        if low is not None: low = min(low, L - p)
    res = []; bud = [budget]
    for st in strides:
        for off in range(st):
            if len(marks) < off + nmark * st + 1: continue
            r = try_stride(marks[off:], st, nmark, cap, bud)
            if isinstance(r, dict): r["offset"] = off; return r
            res.append(r)
    return ("FAILM", res[:3])
def certify(a, b, d, N0, W, nmark=6, cap=40000, strides=tuple(range(1, 17)), ncand=10):
    """Head-reduce the phase-2 start 0 a b 0 d (F-accelerated) for N0 macro steps, pick marker
    candidates (head 0, fixed first two arguments) seen in the next W steps, infer a grammar for
    the marker items and check the recurrence set. Returns a dict on success."""
    s = Sim(a, b, d)
    while s.n < N0:
        if s.step() is None: return ("HEADSTUCK", s.n)
    cnt = Counter()
    for _ in range(W):
        if s.h == 0 and len(s.stk) >= 2: cnt[(s.stk[-1], s.stk[-2])] += 1
        if s.step() is None: return ("HEADSTUCK", s.n)
    cands = sorted([k for k, c in cnt.items() if c >= 3], key=lambda k: (SZ[k[0]] + SZ[k[1]], -cnt[k]))[:ncand]
    fails = []; snap = (s.h, list(s.stk), s.n)
    for cp in (min(3000, cap), cap):          # cheap pass first, then the full closure cap
        for m1, m2 in cands:
            s = Sim(0, 0, 0); s.h, s.n = snap[0], snap[2]; s.stk = list(snap[1])   # every candidate from the same state
            r = try_marker(s, m1, m2, nmark, cp, strides, maxsteps=max(200000, 10 * W), budget=10 if cp < cap else 40)
            if isinstance(r, dict):
                r["marker"] = (shw(m1, 12), shw(m2, 12)); r["m1"] = m1; r["m2"] = m2; return r
            if r[0] == "HEADSTUCK": return r
            fails.append(r)
        if cp == cap: break
    return ("FAIL", fails[:2])
def member_start(G, start, items):
    """Is the concrete state with these first items in the start config's denotation? (Each start
    item is either the concrete item itself or a nonterminal whose FIRST production — the base — is
    the concrete item; that is membership by the grammar's base case.)"""
    if len(items) < len(start): return False
    for r, x in enumerate(start):
        if items[r] == x: continue
        if H[x] < 0 and not A[x] and G.prods[H[x]][0] == items[r]: continue
        return False
    return True

# ---------------- {S,C} reference (for the 13-step entry check) ----------------
def sc_numeral(n):
    t = 'S'
    for _ in range(n): t = (('C', 'C'), t)
    return t
def sc_of_nc(t):
    r = sc_numeral(H[t])
    for x in A[t]: r = (r, sc_of_nc(x))
    return r
def sc_lo_step(t):
    """One leftmost-outermost {S,C} step (None if normal)."""
    spine = []; h = t
    while isinstance(h, tuple): spine.append(h[1]); h = h[0]
    args = spine[::-1]
    if len(args) >= 3 and h in ('S', 'C'):
        x, y, z = args[0], args[1], args[2]
        r = ((x, z), (y, z)) if h == 'S' else ((x, z), y)
        for u in args[3:]: r = (r, u)
        return r
    for i, u in enumerate(args):
        v = sc_lo_step(u)
        if v is not None:
            r = h
            for j, w in enumerate(args): r = (r, v if j == i else w)
            return r
    return None
