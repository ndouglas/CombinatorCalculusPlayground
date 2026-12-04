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
