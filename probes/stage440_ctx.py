# Stage 440: context-tower templates -- the Python twin of Universality/TemplatesCtx.lean, the rotation-canonicalising
# extractor and the ctx witness pipeline.
# A context template is (core, tows) as Stage 437's (probes/stage437_templates.py: nested tuples ('app', f, x) over
# 'S', shape holes 'x<n>', tower holes 't<n>'; one index space, the number is the Lean var index), but tows maps each
# tower hole to (C, b) with C a CONTEXT: a term in which the reserved hole BOX = 'x1000' (Lean `.var box`, box = 1000)
# may occur any number of times (a duplicating context; C = f BOX is Stage 437's layer, to_ctx).  A coherent valuation
# has rho h = (u |-> rho C[BOX := u])^[k] (rho b), k >= 2 (Lean CoherentC).
# The checker is ALIGNED with Lean checkTemplatesC case by case (the alignment table is in the Stage 440 report):
#   match_all_c / match_template_c  <-> matchTC (mArgsC, mTC, mTowC; BOX bound per LAYER to the source subterm at the
#       first BOX of C in pre-order (box_at = boxAt), every other BOX must equal it; a source tower hole (C', b') is
#       matched with BOX <-> BOX; NO binding may contain BOX (bindTowC / the shape case refuse occursBox))
#   closure_c / check_templates_c   <-> runTC / checkTemplatesC (match before the fuel test; a head tower hole split
#       once, kappa = 2 (h := C[C[b]]) and kappa = kappa' + 1 (h := C[h'], h' = fresh_idx_c over (C, b)), refused when
#       the fresh index reaches box; 255 splits; wf_template_c = wfTemplateC)
# Differences, all conservative (the twin can only reject what Lean accepts, never the converse): the twin needs
# tower keys named t<n>, refuses a template naming both x<n> and t<n> (one Lean var), and atoms other than 'S' and
# holes ('malformed'); it does not model Lean's matcher fuel (2 * sizes + 4, never binding on the sets produced here)
# nor the run fuel N + 257 (a run path has <= N steps and <= 255 splits).
# The extractor (extract_templates_c, Stage 440): the D1 duplicating-context chains (the (A3) a3_dup abstraction: a
# node v is C^k[b] when its context w.r.t. walk(v, p), p a path of length <= 3, expanded to depth 4 with every
# occurrence of the inner node as BOX, repeats k >= 2 times with identical leaves) over the Stage 437 trace window,
# skeletons with per-position height rows, offset classes (Stage 438), one hole per (class, C, b, offset), ROTATION
# canonicalisation (C = F[G] with F a linear one-layer prefix and b = F[b']: the hole is F[h'] with h' over
# (G o F, b'), the same height; equal entries merge), then one hole per (class, C, b) at its least offset with explicit
# layers C^(c - cmin)[t] (the (C3) spike's c3_dtconv), accepted by check_templates_c at TMPL_N; witness_c(t) is
# eKind's data {'kind': 'ctx', Ts, N, n0, i, m} (minimise_c, re-checked by e_kind_c).  The prototypes under
# probes/prototypes/stage440/ are the reference; nothing is imported from them.
# Pipeline: stage437_templates.raw_witness falls back to raw_witness_c on a not-tower-regular side
# (STATS['ctx-witness']); e_kind / minimise_witness dispatch on w['kind']; lean_template_c / lean_witness_c render
# the Lean TemplateC / TemplateWitnessC literals (BOX as (.var 1000)), wrapped as EWitness by stage437's lean_witness
# when its EWITNESS flag is set.
# No CLI: a library for stage437_templates (raw_witness / e_kind / emit-examples --ewitness) and the Stage 440 tests.
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage437_templates as T

A = C.sym_app
BOX_INDEX = 1000            # Lean box
BOX = 'x1000'               # the reserved context hole; lean_sterm renders it (.var 1000)
MAX_SPLITS = 255            # Lean checkTemplatesC split budget
EQ_CAP = 500_000            # entries of the DAG-equality / box-occurrence memos before they are reset
RENDER_CAP = 2_000_000      # tree nodes of one rendered witness (renderings are capped; the spike's uncapped print
                            # reached 3.8 GB)
CACHE_NODES = 200_000       # template sets above this many tree nodes are not memoised by check_templates_c

# ---- DAG-aware helpers (terms share subterms: a duplicating context plugs ONE object into every BOX) ----
_EQ = {}
_HB = {}

def _reset_memos():
    _EQ.clear(); _HB.clear()

def eq(a, b):
    """structural equality of DAG-shared terms (memoised by id; the memo keeps both sides alive)"""
    if a is b:
        return True
    if not isinstance(a, tuple) or not isinstance(b, tuple):
        return a == b
    key = (id(a), id(b))
    r = _EQ.get(key)
    if r is not None:
        return r[2]
    if len(_EQ) > EQ_CAP:
        _EQ.clear()
    res = eq(a[1], b[1]) and eq(a[2], b[2])
    _EQ[key] = (a, b, res)
    return res

def has_box(t):
    """Lean occursBox (memoised by id)"""
    if not isinstance(t, tuple):
        return t == BOX
    r = _HB.get(id(t))
    if r is not None:
        return r[1]
    if len(_HB) > EQ_CAP:
        _HB.clear()
    res = has_box(t[1]) or has_box(t[2])
    _HB[id(t)] = (t, res)
    return res

def subst(t, m):
    """simultaneous substitution of atoms by the dict m (one pass, memoised by id: sharing is kept)"""
    memo = {}
    def go(u):
        if not isinstance(u, tuple):
            return m.get(u, u)
        k = id(u)
        v = memo.get(k)
        if v is None:
            v = memo[k] = ('app', go(u[1]), go(u[2]))
        return v
    return go(t)

def plug(Cx, u):
    """Lean plugC C u = ssub box u C"""
    return T.subst_atom(Cx, BOX, u)

def count_box(t):
    """the number of BOX occurrences in the tree of t"""
    memo = {}
    def go(u):
        if not isinstance(u, tuple):
            return 1 if u == BOX else 0
        r = memo.get(id(u))
        if r is None:
            r = memo[id(u)] = go(u[1]) + go(u[2])
        return r
    return go(t)

def _tree_size(t, memo):
    """tree size of a DAG-shared term (memoised by id; the terms stay alive in the caller)"""
    stack = [t]
    while stack:
        u = stack[-1]
        if not isinstance(u, tuple) or id(u) in memo:
            stack.pop(); continue
        kids = [v for v in u[1:] if isinstance(v, tuple) and id(v) not in memo]
        if kids:
            stack.extend(kids); continue
        memo[id(u)] = 1 + sum(memo[id(v)] if isinstance(v, tuple) else 1 for v in u[1:])
        stack.pop()
    return memo[id(t)] if isinstance(t, tuple) else 1

def tree_size(t):
    return _tree_size(t, {})

def template_size(Tm):
    """tree nodes of a template (core, every context and base)"""
    core, tows = Tm
    memo = {}
    return _tree_size(core, memo) + sum(_tree_size(Cx, memo) + _tree_size(b, memo) for Cx, b in tows.values())

def to_ctx(Tm):
    """Lean toCtx: the Stage 437 layer f is the context f BOX"""
    core, tows = Tm
    return core, {h: (A(f, BOX), b) for h, (f, b) in tows.items()}

# ---- indices (Lean STerm.maxVar / maxVarNB / freshIdxC) ----
def _atoms(t):
    return T.atoms_of(t, set())

def _idx(a):
    """the Lean var index of an atom (None for 'S')"""
    return None if a == 'S' else int(a[1:])

def max_var(t):
    """Lean STerm.maxVar: 0 without holes, else 1 + the largest index"""
    return max((_idx(a) + 1 for a in _atoms(t) if a != 'S'), default=0)

def max_var_nb(t):
    """Lean STerm.maxVarNB: maxVar ignoring BOX"""
    return max((_idx(a) + 1 for a in _atoms(t) if a != 'S' and _idx(a) != BOX_INDEX), default=0)

def fresh_idx_c(t, tab):
    """Lean freshIdxC t tab = max 1 (freshIdxNB t tab): above every index of the state but box"""
    r = max_var_nb(t)
    for h, (Cx, b) in tab.items():
        r = max(r, _idx(h) + 1, max_var_nb(Cx), max_var_nb(b))
    return max(1, r)

# ---- the matcher (twin of Lean mTC / mTowC / mArgsC / matchTC) ----
def box_at(Cx, s):
    """Lean boxAt C s: the source subterm at the first BOX of C (pre-order), following s's structure"""
    if not isinstance(Cx, tuple):
        return s if Cx == BOX else None
    if not isinstance(s, tuple):
        return None
    i = box_at(Cx[1], s[1])
    return i if i is not None else box_at(Cx[2], s[2])

def _m(p, s, th, tab, tows, bx):
    """Lean mTC: every extension of th under which the pattern p matches the source s (source table tab), BOX
    standing for bx (None: BOX matches nothing)"""
    if not isinstance(p, tuple):
        if p == BOX:                                    # Lean: the p = box test comes first
            if bx is not None and eq(s, bx):
                yield th
            return
        if T.is_hole(p):
            if p in th:                                 # blook: a bound hole needs its binding
                if eq(th[p], s):
                    yield th
                return
            if p in tows:                               # an unbound tower hole: mTowC, then bindTowC
                Cx, b = tows[p]
                for th1 in _mtow(Cx, b, s, th, tab, tows, 0):
                    if has_box(s):
                        continue
                    if p in th1:                        # bindTow: bound by its own layers / base (a cyclic table)
                        if eq(th1[p], s):
                            yield th1
                    else:
                        th2 = dict(th1); th2[p] = s
                        yield th2
                return
            if has_box(s):                              # an unbound shape hole: never binds a term containing BOX
                return
            th2 = dict(th); th2[p] = s
            yield th2
            return
        if p == s:                                      # the literal S
            yield th
        return
    if isinstance(s, tuple):
        for th1 in _m(p[1], s[1], th, tab, tows, bx):
            yield from _m(p[2], s[2], th1, tab, tows, bx)

def _mtow(Cx, b, s, th, tab, tows, n):
    """Lean mTowC: the context tower C^[kappa] b against s, n layers peeled: peel one more (C against s with BOX bound
    to box_at(C, s), the tower going on there); or a source tower hole (C', b') (C against C' with BOX <-> BOX, b
    against b'); or, for n >= 2, a rest matching b"""
    if Cx == BOX:
        # C = BOX: Lean's peel re-enters the same source with n + 1 until its fuel runs out; every level contributes
        # the source-hole and the n >= 2 base alternatives with the same binding -- once each here (as a set)
        yield from _mtow_stop(Cx, b, s, th, tab, tows, 2)
        return
    i = box_at(Cx, s)
    if i is not None:
        for th1 in _m(Cx, s, th, tab, tows, i):
            yield from _mtow(Cx, b, i, th1, tab, tows, n + 1)
    yield from _mtow_stop(Cx, b, s, th, tab, tows, n)

def _mtow_stop(Cx, b, s, th, tab, tows, n):
    if not isinstance(s, tuple) and s in tab:
        Cs, bs = tab[s]
        for th1 in _m(Cx, Cs, th, tab, tows, BOX):
            yield from _m(b, bs, th1, tab, tows, None)
    if n >= 2:
        yield from _m(b, s, th, tab, tows, None)

def _match_iter(Tm, state):
    core, tows = Tm
    t, tab = state
    ch, cargs = C.sym_spine(core)
    h, a = C.sym_spine(t)
    if ch != 'S' or h != 'S' or len(a) < len(cargs):
        return
    def go(i, th):
        if i == len(cargs):
            yield th
            return
        for th1 in _m(cargs[i], a[i], th, tab, tows, None):
            yield from go(i + 1, th1)
    for th in go(0, {}):
        if all(k in th for k in tows):                  # Lean matchTC: every tower hole of T bound
            yield th, a[len(cargs):]

def match_all_c(Tm, state):
    """Lean matchTC T tab t: every (binding, trailing arguments), in Lean's enumeration order"""
    return list(_match_iter(Tm, state))

def match_template_c(Tm, state):
    """the first match of the state (term, table) against the context template, or None"""
    return next(_match_iter(Tm, state), None)

# ---- the checker (twin of Lean runTC / wfTemplateC / checkTemplatesC) ----
def wf_template_c(Tm):
    """Lean wfTemplateC: S-headed core, core.maxVar <= box, no BOX in the core; every entry the first for its key
    (a dict), key < box, base.maxVar <= box, no BOX in a base"""
    core, tows = Tm
    if C.sym_spine(core)[0] != 'S' or max_var(core) > BOX_INDEX or has_box(core):
        return False
    return all(_idx(h) < BOX_INDEX and max_var(b) <= BOX_INDEX and not has_box(b) for h, (_, b) in tows.items())

def _twin_ok(Tm):
    """the twin's (conservative) naming discipline: tower keys t<n>, no x<n> beside t<n>, atoms S / holes only"""
    core, tows = Tm
    if any(not (T.is_hole(h) and h[0] == 't') for h in tows):
        return False
    acc = _atoms(core)
    for h, (Cx, b) in tows.items():
        acc.add(h); T.atoms_of(Cx, acc); T.atoms_of(b, acc)
    if any(a != 'S' and not T.is_hole(a) for a in acc):
        return False
    hs = {a for a in acc if a != 'S' and a != BOX}
    return not any(a[0] == 'x' and 't' + a[1:] in hs for a in hs)

def _split_c(t, tab, h, fresh):
    """Lean runTC's two branches: kappa = 2 (h := C[C[b]]), kappa = kappa' + 1 (h := C[h'], h' = t<fresh> over
    (C, b), the entry first); tabSub substitutes h in every other entry"""
    Cx, b = tab[h]
    out = []
    for r, new in ((plug(Cx, plug(Cx, b)), None), (plug(Cx, 't%d' % fresh), 't%d' % fresh)):
        tab2 = {new: (Cx, b)} if new else {}
        for k, (Ck, bk) in tab.items():
            if k != h:
                tab2[k] = (T.subst_atom(Ck, h, r), T.subst_atom(bk, h, r))
        out.append((T.subst_atom(t, h, r), tab2))
    return out

def _match_any_c(Ts, allowed, t, tab):
    for j in allowed:
        if match_template_c(Ts[j], (t, tab)) is not None:
            return j
    return None

def closure_c(Ts, i, N, allowed=None):
    """(ok, info): Lean runTC Ts N (fuel) 255 core tows 0 for Ts[i] (targets restricted to `allowed`); info = (max
    matched step count, targets, splits) or the failure reason"""
    allowed = range(len(Ts)) if allowed is None else allowed
    core, tows = Ts[i]
    if not wf_template_c(Ts[i]) or not _twin_ok(Ts[i]):
        return False, 'malformed'
    _reset_memos()
    work = [(core, dict(tows), 0)]
    maxn, targets, splits = 0, set(), 0
    while work:
        t, tab, n = work.pop()
        if n >= 1:                                      # match before the fuel test
            j = _match_any_c(Ts, allowed, t, tab)
            if j is not None:
                maxn = max(maxn, n); targets.add(j)
                continue
        if n >= N:
            return False, 'fuel'
        h, a = C.sym_spine(t)
        if h != 'S':
            if h not in tab:
                return False, 'var-head'
            splits += 1
            if splits > MAX_SPLITS:
                return False, 'branches'
            fresh = fresh_idx_c(t, tab)
            if fresh >= BOX_INDEX:
                return False, 'fresh'
            for t2, tab2 in reversed(_split_c(t, tab, h, fresh)):   # kappa = 2 explored first (popped first)
                work.append((t2, tab2, n))
            continue
        t2 = C.sym_head_step(t)
        if t2 is None:
            return False, 'underflow'
        work.append((t2, tab, n + 1))
    return True, (maxn, targets, splits)

_CHECKED = {}

def check_templates_c(Ts, N):
    """Lean checkTemplatesC Ts N: non-empty, N >= 1, every template well-formed and its run closing"""
    if not Ts or N < 1:
        return False
    small = sum(template_size(Tm) for Tm in Ts) <= CACHE_NODES     # repr is tree-sized: cache small sets only
    key = (repr(Ts), N) if small else None
    r = _CHECKED.get(key) if small else None
    if r is None:
        r = all(closure_c(Ts, i, N)[0] for i in range(len(Ts)))
        if small:
            if len(_CHECKED) > 2000:
                _CHECKED.clear()
            _CHECKED[key] = r
    return r

def reset_caches():
    _CHECKED.clear(); _reset_memos()

# ---- minimisation (as stage437 minimise, over closure_c) ----
def _check_all_c(Ts, allowed, N):
    res = {}
    for i in allowed:
        res[i] = closure_c(Ts, i, N, allowed)
        if not res[i][0]:
            return None
    return res

def minimise_c(Ts, N, start=0):
    """(Ts', N'): stage437 minimise over the context checker -- a closed subset reachable from Ts[start], greedily
    minimised (largest templates dropped first), start first, N' the least closing bound <= N"""
    res = _check_all_c(Ts, list(range(len(Ts))), N)
    if res is None:
        raise ValueError("minimise_c: the template set is not closed")
    K = sorted(T._reachable(res, start))
    res = _check_all_c(Ts, K, N)
    for i in sorted(K, key=lambda i: -template_size(Ts[i])):
        if i == start or i not in K:
            continue
        K2 = [j for j in K if j != i]
        r2 = _check_all_c(Ts, K2, N)
        if r2 is not None:
            K = sorted(T._reachable(r2, start))
            res = _check_all_c(Ts, K, N)
    order = [start] + [j for j in K if j != start]
    Tm = [Ts[j] for j in order]
    Nm = max(res[j][1][0] for j in K)
    for N2 in range(Nm, N + 1):
        if _check_all_c(Ts, K, N2) is not None:
            return Tm, N2
    raise ValueError("minimise_c: the minimised set is not closed within the input bound")

# ---- concrete validation (random instances reach an instance of Ts within N concrete head steps) ----
def instance_c(Tm, rnd, heights=(2, 2, 3, 4, 5, 9)):
    """a random coherent instance of the core: fresh atoms for shape holes, a random height per tower hole"""
    core, tows = Tm
    val, memo = {}, {}
    def sub(t):
        if isinstance(t, tuple):
            r = memo.get(id(t))
            if r is None:
                r = memo[id(t)] = (t, ('app', sub(t[1]), sub(t[2])))
            return r[1]
        if t == BOX:
            return t
        if t in tows:
            if t not in val:
                Cx, b = tows[t]
                Cv, v = sub(Cx), sub(b)
                for _ in range(rnd.choice(heights)):
                    v = plug(Cv, v)
                val[t] = v
            return val[t]
        return 'a' + t[1:] if T.is_hole(t) else t
    return sub(core)

def validate_concrete_c(Ts, N, trials, rnd):
    """failures: random instances (2 trailing atoms) of each template that do not reach an instance of Ts in 1..N
    concrete head steps"""
    fails = 0
    for Tm in Ts:
        for _ in range(trials):
            _reset_memos()
            u = A(instance_c(Tm, rnd), 'b0', 'b1')
            good = False
            for _n in range(N):
                u = C.sym_head_step(u)
                if u is None:
                    break
                if any(match_template_c(T2, (u, {})) is not None for T2 in Ts):
                    good = True
                    break
            fails += not good
    return fails

# ---- Lean emission ----
def lean_template_c(Tm):
    """the Lean TemplateC literal ⟨core, [(h, C, b), ..]⟩ (BOX renders (.var 1000))"""
    core, tows = Tm
    return (f"⟨{C.lean_sterm(core)}, [" + ", ".join(
        f"({T.hole_index(h)}, {C.lean_sterm(Cx)}, {C.lean_sterm(b)})" for h, (Cx, b) in tows.items()) + "]⟩")

def lean_witness_c(w):
    """the Lean TemplateWitnessC literal ⟨Ts, N, n₀, i, m⟩ (refused beyond RENDER_CAP tree nodes)"""
    if sum(template_size(Tm) for Tm in w['Ts']) > RENDER_CAP:
        raise ValueError("lean_witness_c: witness beyond RENDER_CAP tree nodes")
    return f"⟨{C.lean_list(w['Ts'], lean_template_c)}, {w['N']}, {w['n0']}, {w['i']}, {w['m']}⟩"

# ---- the extractor: D1 duplicating-context chains over the Stage 437 trace window ----
EXP = 4                     # depth of a context's expansion (a3_dup EXP)
PATHS = [''.join('LR'[(i >> j) & 1] for j in range(n)) for n in range(1, 4) for i in range(2 ** n)]   # a3 paths(3)

class _Hc:
    """hash-consed pattern terms (one per extraction, dropped afterwards): structurally equal terms are one object,
    so equality is identity and keys are ids"""
    def __init__(self):
        self.tab = {}

    def app(self, f, x):
        k = (f if type(f) is str else id(f), x if type(x) is str else id(x))
        r = self.tab.get(k)
        if r is None:
            r = self.tab[k] = ('app', f, x)
        return r

    def intern(self, t):
        memo = {}
        def go(u):
            if not isinstance(u, tuple):
                return u
            r = memo.get(id(u))
            if r is None:
                r = memo[id(u)] = (u, self.app(go(u[1]), go(u[2])))
            return r[1]
        return go(t)

    def subst(self, t, m):
        memo = {}
        def go(u):
            if not isinstance(u, tuple):
                return m.get(u, u)
            r = memo.get(id(u))
            if r is None:
                r = memo[id(u)] = self.app(go(u[1]), go(u[2]))
            return r
        return go(t)

    def plug(self, Cx, u):
        return self.subst(Cx, {BOX: u})

class _D1:
    """the D1 abstraction (a3_dup, identical leaves): chain(p, v) = (ctx, k, base, leaves) when v = C^k[base] along
    the path p (C the context of v w.r.t. walk(v, p), expanded to depth EXP, every occurrence of the inner node a
    hole, the other frontier nodes leaves by id); computed lazily (it is structural: the same on any store)"""
    def __init__(self, st):
        self.nd, self.ch = st.node, {}

    def walk(self, v, p):
        nd = self.nd
        for c in p:
            t = nd[v]
            if not isinstance(t, tuple):
                return None
            v = t[0] if c == 'L' else t[1]
        return v

    def ctx(self, v, w):
        nd, leaves = self.nd, []
        def go(u, d):
            if u == w:
                return ('hole',)
            t = nd[u]
            if d == 0 or not isinstance(t, tuple):
                leaves.append(u)
                return ('leaf', u)
            return ('pair', go(t[0], d - 1), go(t[1], d - 1))
        return go(v, EXP), leaves

    def chain(self, p, v):
        seq, u = [], v
        while (p, u) not in self.ch:
            w = self.walk(u, p)
            if w is None:
                self.ch[(p, u)] = None
                break
            seq.append((u, w)); u = w
        for u, w in reversed(seq):
            c, leaves = self.ctx(u, w)
            cw = self.ch[(p, w)]
            self.ch[(p, u)] = (c, cw[1] + 1, cw[2], leaves) if cw is not None and cw[0] == c else (c, 1, w, leaves)
        return self.ch[(p, v)]

    def best(self, v):
        """the first path (PATHS order) whose chain at v has height >= 2"""
        for p in PATHS:
            c = self.chain(p, v)
            if c is not None and c[1] >= 2:
                return p, c
        return None

def _strip(ct):
    if ct[0] == 'leaf':
        return ('leaf',)
    if ct[0] == 'hole':
        return ct
    return ('pair', _strip(ct[1]), _strip(ct[2]))

def _skeletons(st, cores):
    """OrderedDict skeleton -> height rows: per window state, its argument patterns with every D1 tower (k >= 2) as
    ('T', p, context shape, parts, base) and heights in DFS order (the tower, its context parts, its base); raises
    T._TooBig beyond TEMPLATE_CAP tree nodes per argument (a3_dshare skeletons)"""
    D = _D1(st)
    memo = {}
    def go(v):
        r = memo.get(v)
        if r is not None:
            return r
        nd = st.node[v]
        if not isinstance(nd, tuple):
            r = (T._atom_pat(nd), (), 1)
        else:
            bc = D.best(v)
            if bc is not None:
                p, (ct, k, base, leaves) = bc
                parts = [go(u) for u in leaves]
                bp = go(base)
                r = (('T', p, _strip(ct), tuple(x[0] for x in parts), bp[0]),
                     (k,) + sum((x[1] for x in parts), ()) + bp[1], 1 + sum(x[2] for x in parts) + bp[2])
            else:
                a, b = go(nd[0]), go(nd[1])
                r = (('A', a[0], b[0]), a[1] + b[1], a[2] + b[2] + 1)
            if r[2] > T.TEMPLATE_CAP:
                raise T._TooBig()
        memo[v] = r
        return r
    out = collections.OrderedDict()
    for args in cores:
        ps = [go(x) for x in args]
        out.setdefault(tuple(p[0] for p in ps), []).append(sum((p[1] for p in ps), ()))
    return out

def _skel_atoms(sk):
    """every string inside a skeleton (all tuple fields: tags, paths, atoms)"""
    acc, seen, stack = set(), set(), [sk]
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            if id(u) not in seen:
                seen.add(id(u)); stack.extend(u)
        elif isinstance(u, str):
            acc.add(u)
    return acc

def _build(hc, sk, rows, nxt):
    """the parameter-form template of one skeleton (a3_pt build): constant positions concretised, varying positions
    grouped into offset classes (Stage 438: i joins the first representative with a constant height difference), one
    hole per (class, C, b, offset c) as {h: (C, b, class, c)} (class height kappa >= 2 = the least height of the
    class, hole height kappa + c); None when a class's least height is < 2"""
    rows = sorted(set(rows))
    r0 = rows[0]
    vary = [i for i in range(len(r0)) if len({r[i] for r in rows}) > 1]
    cls, reps = {}, []
    for i in vary:
        for rep in reps:
            if len({r[i] - r[rep] for r in rows}) == 1:
                cls[i] = rep
                break
        else:
            reps.append(i); cls[i] = i
    off = {i: r0[i] - r0[cls[i]] for i in vary}
    minoff = {}
    for i in vary:
        minoff[cls[i]] = min(minoff.get(cls[i], off[i]), off[i])
    if any(min(r[rep] for r in rows) + minoff[rep] < 2 for rep in reps):
        return None
    it, holes, tows = [0], {}, {}
    def fill(ct, parts, k):
        if ct[0] == 'hole':
            return BOX
        if ct[0] == 'leaf':
            k[0] += 1
            return parts[k[0] - 1]
        f = fill(ct[1], parts, k)
        return hc.app(f, fill(ct[2], parts, k))
    def go(p):
        if not isinstance(p, tuple):
            return p
        if p[0] == 'A':
            f = go(p[1])
            return hc.app(f, go(p[2]))
        i = it[0]; it[0] += 1
        parts = [go(x) for x in p[3]]
        b = go(p[4])
        Cx = fill(p[2], parts, [0])
        if i not in cls:
            u = b
            for _ in range(r0[i]):
                u = hc.plug(Cx, u)
            return u
        rep = cls[i]
        key = (rep, id(Cx), id(b), off[i] - minoff[rep])
        if key not in holes:
            h = 't%d' % nxt[0]; nxt[0] += 1
            holes[key] = h; tows[h] = (Cx, b, rep, off[i] - minoff[rep])
        return holes[key]
    core = 'S'
    for p in sk:
        core = hc.app(core, go(p))
    return core, tows

def rotate(Cx, b, hc=None):
    """the rotation of a context tower (Cx, b): while Cx = F[G] with F a linear one-layer prefix (app a BOX or
    app BOX a, a free of BOX) and b = F[b'], C^j[b] = F[(G o F)^j[b']]: -> (F as [('L', a) | ('R', a)], outermost
    first; G o F; b')"""
    app = hc.app if hc else A
    sub = hc.subst if hc else subst
    F = []
    while isinstance(Cx, tuple) and isinstance(b, tuple):
        l, r = Cx[1], Cx[2]
        if not has_box(l) and has_box(r) and eq(b[1], l):
            F.append(('L', l)); Cx = sub(r, {BOX: app(l, BOX)}); b = b[2]
        elif not has_box(r) and has_box(l) and eq(b[2], r):
            F.append(('R', r)); Cx = sub(l, {BOX: app(BOX, r)}); b = b[1]
        else:
            break
    return F, Cx, b

def wrap(F, u, app=A):
    """F[u] for a rotation prefix F"""
    for side, a in reversed(F):
        u = app(a, u) if side == 'L' else app(u, a)
    return u

def canon(Tm, hc=None, fresh=None):
    """rotation canonicalisation (the (C3) spike's c3_rot): every hole h over (C, b, *extra) whose tower rotates
    (F non-empty) becomes F[h'] with h' over (G o F, b', *extra) (an existing hole with that entry, else a fresh one);
    holes with equal entries merge; repeated (<= 8 rounds); unused holes dropped.  A pure re-expression: the same
    instances at the same heights"""
    hc = hc or _Hc()
    core, tows = Tm
    core = hc.intern(core)
    tows = {h: (hc.intern(e[0]), hc.intern(e[1])) + tuple(e[2:]) for h, e in tows.items()}
    if fresh is None:
        acc = T.atoms_of(core, set())
        for e in tows.values():
            T.atoms_of(e[0], acc); T.atoms_of(e[1], acc)
        fresh = [1 + max([T.hole_index(a) for a in acc if T.is_hole(a) and a != BOX] +
                         [T.hole_index(h) for h in tows] + [-1])]
    ekey = lambda e: (id(e[0]), id(e[1])) + tuple(e[2:])
    for _ in range(8):
        m, new = {}, {}
        key2h = {}
        for h, e in tows.items():
            key2h.setdefault(ekey(e), h)
        for h, e in tows.items():
            F, C2, b2 = rotate(e[0], e[1], hc)
            if not F:
                continue
            e2 = (C2, b2) + tuple(e[2:])
            h2 = key2h.get(ekey(e2))
            if h2 is None:
                h2 = 't%d' % fresh[0]; fresh[0] += 1
                key2h[ekey(e2)] = h2; new[h2] = e2
            m[h] = wrap(F, h2, hc.app)
        seen = {}
        for h, e in tows.items():
            if h in m:
                continue
            k = ekey(e)
            if k in seen and seen[k] != h:
                m[h] = seen[k]
            else:
                seen[k] = h
        if not m:
            break
        tows.update(new)
        for h in m:
            tows.pop(h, None)
        core = hc.subst(core, m)
        tows = {h: (hc.subst(e[0], m), hc.subst(e[1], m)) + tuple(e[2:]) for h, e in tows.items()}
    used = T.atoms_of(core, set())
    changed = True
    while changed:
        changed = False
        for h, e in tows.items():
            if h in used:
                a = T.atoms_of(e[1], T.atoms_of(e[0], set()))
                if not a <= used:
                    used |= a; changed = True
    return core, {h: e for h, e in tows.items() if h in used}

def _convert(hc, Tm):
    """one hole per (class, C, b) at its least offset cmin, a hole at offset c written C^(c - cmin)[t] (the (C3)
    spike's c3_dtconv, grouped by (class, C, b)): the plain context-tower language, independent heights"""
    core, tows = Tm
    groups = collections.OrderedDict()
    for h, (Cx, b, rep, c) in tows.items():
        groups.setdefault((rep, id(Cx), id(b)), []).append((c, h))
    m, new = {}, {}
    for key, hs in groups.items():
        cmin, t = min(hs, key=lambda x: x[0])
        Cx, b = tows[t][0], tows[t][1]
        new[t] = (Cx, b)
        for c, h in hs:
            if h != t:
                u = t
                for _ in range(c - cmin):
                    u = hc.plug(Cx, u)
                m[h] = u
    return hc.subst(core, m), {h: (hc.subst(Cx, m), hc.subst(b, m)) for h, (Cx, b) in new.items()}

def _renumber(hc, Tm):
    """tower holes renamed t<base>, t<base + 1>, .. (table order), base above every shape index; None when an index
    would reach box"""
    core, tows = Tm
    acc = T.atoms_of(core, set())
    for Cx, b in tows.values():
        T.atoms_of(Cx, acc); T.atoms_of(b, acc)
    base = 1 + max([T.hole_index(a) for a in acc if a[0] == 'x' and T.is_hole(a) and a != BOX] + [-1])
    if base + len(tows) > BOX_INDEX:
        return None
    m = {h: 't%d' % (base + j) for j, h in enumerate(tows)}
    return hc.subst(core, m), {m[h]: (hc.subst(Cx, m), hc.subst(b, m)) for h, (Cx, b) in tows.items()}

STATS = collections.Counter()

def extract_templates_c(trace_term, steps=T.EXTRACT_STEPS):
    """the context-tower template set of the trace window (one candidate), accepted by check_templates_c at
    TMPL_N, or None (STATS['ctx-fail:<why>'])"""
    Ts, why = _extract(trace_term, steps)
    if Ts is None:
        STATS['ctx-fail:' + why] += 1
    return Ts

def _extract(trace_term, steps):
    LO, HI, H = steps // 2, 3 * steps // 4, steps // 4
    st = T.Store(); S = st.atom('S')
    states, lens, why = T._trace(st, S, st.from_sym(trace_term), steps)
    if why:
        return None, 'trace'
    cores = []
    for n in range(LO, HI + 1):
        u = min(lens[n:n + H + 1]) - 3
        cores.append(st.spine(states[n])[1][:lens[n] - u])
    try:
        sks = _skeletons(st, cores)
    except T._TooBig:
        return None, 'big'
    del states, st
    hc, Ts = _Hc(), []
    for sk, rows in sks.items():
        shapes = [T.hole_index(a) for a in _skel_atoms(sk) if T.is_hole(a) and a[0] == 'x']
        nxt = [1 + max(shapes, default=-1)]
        Tm = _build(hc, sk, rows, nxt)
        if Tm is None:
            return None, 'low-height'
        if template_size((Tm[0], {h: e[:2] for h, e in Tm[1].items()})) > T.TEMPLATE_CAP:
            return None, 'big'
        Tm = _renumber(hc, _convert(hc, canon(Tm, hc, nxt)))
        if Tm is None:
            return None, 'index'
        if template_size(Tm) > T.TEMPLATE_CAP:
            return None, 'big'
        if Tm not in Ts:
            Ts.append(Tm)
        if len(Ts) > T.MAX_TEMPLATES:
            return None, 'too-many'
    if not check_templates_c(Ts, T.TMPL_N):
        return None, 'not-closed'
    return Ts, None

# ---- witnesses (Lean eKind's ctx case) ----
def _entry_c(Ts, t, limit=T.ENTRY_LIMIT):
    u = t
    for n in range(limit + 1):
        h, a = C.sym_spine(u)
        if h != 'S':
            return None
        for j, Tm in enumerate(Ts):
            m = len(C.sym_spine(Tm[0])[1])
            if len(a) >= m and match_template_c(Tm, (A(h, *a[:m]), {})) is not None:
                return n, j
        u = C.sym_head_step(u)
        if u is None:
            return None
    return None

def e_kind_c(t, w):
    """twin of Lean eKind t (.ctx w): ('ediv', eng, items, w) when t head-reduces in n0 steps to a spine h a_1 .. a_M,
    M >= m (the arity of Ts[i]'s core), eng = h a_1 .. a_m with eng.maxVar < box an instance of Ts[i], and
    checkTemplatesC Ts N; else None"""
    Ts, N, n0, i, m = w['Ts'], w['N'], w['n0'], w['i'], w['m']
    if not (0 <= i < len(Ts)) or len(C.sym_spine(Ts[i][0])[1]) != m or not check_templates_c(Ts, N):
        return None
    u = t
    for _ in range(n0):
        u = C.sym_head_step(u)
        if u is None:
            return None
    h, a = C.sym_spine(u)
    if len(a) < m:
        return None
    eng = A(h, *a[:m])
    if max_var(eng) >= BOX_INDEX:                       # the source never names box
        return None
    _reset_memos()
    if match_template_c(Ts[i], (eng, {})) is None:
        return None
    return ('ediv', eng, a[m:], w)

def raw_witness_c(t):
    """{'kind': 'ctx', Ts, N = TMPL_N, n0, i, m, 'mode': 'ctx'} over the whole extracted set (re-checked by e_kind_c),
    or None"""
    Ts = extract_templates_c(t)
    if Ts is None:
        return None
    e = _entry_c(Ts, t)
    if e is None:
        STATS['ctx-fail:no-entry'] += 1
        return None
    n0, j = e
    w = {'kind': 'ctx', 'Ts': Ts, 'N': T.TMPL_N, 'n0': n0, 'i': j, 'm': len(C.sym_spine(Ts[j][0])[1]), 'mode': 'ctx'}
    if e_kind_c(t, w) is None:
        raise AssertionError(f"ctx witness re-check failed: {t}")
    return w

def minimise_witness_c(w):
    """the same entry over the minimised set (start template first, i = 0)"""
    Tm, N = minimise_c(w['Ts'], w['N'], w['i'])
    return {'kind': 'ctx', 'Ts': Tm, 'N': N, 'n0': w['n0'], 'i': 0, 'm': w['m'], 'mode': w.get('mode', 'ctx')}

def witness_c(t):
    """the minimised ctx witness of t (re-checked by e_kind_c), or None"""
    w = raw_witness_c(t)
    if w is None:
        return None
    wm = minimise_witness_c(w)
    if e_kind_c(t, wm) is None:
        raise AssertionError(f"minimised ctx witness re-check failed: {t}")
    return wm
