# Stage 443: twin separation in the 2-leaf sawtooth -- the peel chain (the Python twin and proof plan of
# CombinatorCalculusPlayground/Universality/TwinSep.lean, Task 2).
# For the twin pair P1 (y1 = S (S (S S) S) (S S S), y2 = S (S S (S S S)) (S (S S S) S); Lean twin1 / twin2,
# probes/stage442_twins.py) the 2-leaf-layer engines F(j, b, y) = T'_j c (T'_{b+1} c) y (Lean saw2F, Sawtooth2.lean) are
# separated by a finite chain of the project's own lemmas.  The chain from the pair (F(j, b, y1), F(j, b, y2)):
#   ('reset',)       j = 0 only: saw2F_reset, F(0, b) ->h F(b+2, b+1)                        (1 head step)
#   ('round', j')    saw2F_round hR j' b': F(j'+1, b') ->h* Z . l(Z, W(b', y, Z)), Z = F(j', b')  (4 + ry head steps)
#   ('peel', sW)     joinable_aligned under NoHnf Z (saw2F_noHnf), equal lengths q: slot sW is W(b', y, Z)
#   ('wsucc', m)     saw2W_succ hR (m-1) Z: W(m, y, Z) ->h* Z . l(Z, W(m-1, y, Z))             (2 + ry head steps)
#   ('peel', sW)     as above (Z unchanged through the whole countdown)
#   ('wzero',)       saw2W_zero: W(0, y, Z) ->h* Z . [y (S S y) Z, y Z (y (S S y) Z)]         (5 head steps)
#   ('peel', 0)      slot 0: y (S S y) Z
#   ('expose', k)    eKind_sound of a template witness (Stage 437) for the symbolic y (S S y) v0, v0 := Z: n0 head steps
#                    to eng . as with NoHnf eng; joinable_aligned on the item k-th FROM THE END (k = EXPOSE_K = 5)
#   ('nf', term)     that item is closed and normalises to S (S S y) (S (S S y)) -- distinct for y1, y2.
# Numbers in the entries: ('round', k): k = the lemma's argument j'-1 (saw2F_round hR k b'); ('wsucc', m): m = the source
# index of W(m, ...), the lemma is applied at m-1; ('expose', 5): the index from the END (EXPOSE_K), aligned index 7.
# Counting convention (pinned by the tests): depth(chain) = the number of 'peel' and 'expose' entries = b + 3 + [j = 0],
# which is exactly the G7 INF separation depth (each peel is one INF level: L0 = slot sW, then L0^b', L1 = W(0)'s slot 0,
# L5 = the expose item); len(chain) = 2 b + 6 + 3 [j = 0].
# check_chain follows the chain on the REAL terms with real head reduction (stage442's tuple terms), asserting every
# claimed HeadSteps (exact step count, literal right-hand side built from lsym as Lean's lOf does), the 600-step no-hnf
# test on every peeled head, equal aligned index on both sides, and the final distinct normal forms.
# Single process; terms are small (no hash-consing); caps HEAD_CAP head steps per claim, NODE_CAP DAG nodes per term.
# Usage: python3 probes/stage443_twinsep.py              -> the proof plan (committed as probes/stage443_chain.out)
#        python3 probes/stage443_twinsep.py check J B    -> check_chain for all j <= J, b <= B (default 3 6), timed
#        python3 probes/stage443_twinsep.py lean         -> the Layer2Round and exposure-witness Lean declarations
import os, sys, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage442_twins as T
import stage434_certs as C
import stage437_templates as X

Y1S = 'S (S (S S) S) (S S S)'
Y2S = 'S (S S (S S S)) (S (S S S) S)'
Y1, Y2 = T.P(Y1S), T.P(Y2S)
TWINS = ((Y1S, Y1, '₁'), (Y2S, Y2, '₂'))
HEAD_CAP = 3000          # head steps allowed per claimed HeadSteps / no-hnf test
NODE_CAP = 200_000       # distinct DAG nodes allowed in any real term (measured by dag_nodes)
NOHNF_STEPS = 600        # the no-hnf test: this many head steps, spine head S with >= 3 arguments throughout
EXPOSE_K = 5             # the exposure item, counted from the END of y (S S y) Z's template-headed spine
WZERO_SLOT = 0           # saw2W_zero's item y (S S y) Z
STATS = {'head_steps': 0, 'max_nodes': 0}

class ChainError(AssertionError):
    pass

app, apps, spine = T.app, T.apps, T.spine
SS = app('S', 'S')
SAW2C = app(app('S', SS), SS)

def tower2(n, x):
    for _ in range(n):
        x = app(SS, x)
    return x

def saw2F(j, b, y):
    return app(app(tower2(j, SAW2C), tower2(b + 1, SAW2C)), y)

def saw2W(m, y, Z):
    return app(app(tower2(m, SAW2C), y), Z)

def exposure_nf(y):
    """S (S S y) (S (S S y)), the exposed normal form"""
    return app(app('S', app(SS, y)), app('S', app(SS, y)))

def subst(t, env):
    if isinstance(t, tuple):
        return ('app', subst(t[1], env), subst(t[2], env))
    return env.get(t, t)

def dag_nodes(t):
    """the number of distinct application nodes of t as a Python DAG (reduction shares subterms; leaves can blow up)"""
    seen, st = set(), [t]
    while st:
        u = st.pop()
        if isinstance(u, tuple) and id(u) not in seen:
            seen.add(id(u)); st.append(u[1]); st.append(u[2])
    return len(seen)

def _note(t):
    n = dag_nodes(t)
    STATS['max_nodes'] = max(STATS['max_nodes'], n)
    if n > NODE_CAP:
        raise ChainError(f"node cap {NODE_CAP} exceeded ({n} DAG nodes)")
    return t

def head_step(t):
    h, a = spine(t)
    if h == 'S' and len(a) >= 3:
        return apps(app(app(a[0], a[2]), app(a[1], a[2])), a[3:])
    return None

def head_steps(t, n):
    """exactly n real head steps from t (ChainError if t reaches a head normal form earlier or n > HEAD_CAP)"""
    if n > HEAD_CAP:
        raise ChainError(f"head cap {HEAD_CAP} < {n}")
    for k in range(n):
        u = head_step(t)
        if u is None:
            raise ChainError(f"head normal form after {k} of {n} steps")
        t = u
        STATS['head_steps'] += 1
    return _note(t)

def no_hnf_test(t, steps=NOHNF_STEPS):
    """the 600-step no-hnf test: every head reduct within `steps` steps is S with >= 3 arguments"""
    for k in range(steps):
        t = head_step(t)
        if t is None:
            return False
        STATS['head_steps'] += 1
        if k % 50 == 49:
            _note(t)
    _note(t)
    return True

# ---- the round data and the exposure witness of each twin ----
_RD, _EX = {}, {}

def round_data(y):
    """dict(q, ry, rH, sW, sH, lsym, gsym) of the twin y (term or string): y v0 v1 ->h^ry v0 . lsym (stage434_certs)"""
    ys = y if isinstance(y, str) else T.show(y)
    if ys not in _RD:
        ry, lsym = C.sym_round(ys)
        sW, sH, rH, gsym = C.slots(lsym)
        _RD[ys] = dict(q=len(lsym), ry=ry, rH=rH, sW=sW, sH=sH, lsym=lsym, gsym=gsym)
    return _RD[ys]

def expose_sym(y):
    """the symbolic y (S S y) v0 (v0 = Z) whose template witness is the exposure step"""
    return app(app(y, app(SS, y)), 'v0')

def expose_data(y):
    """dict(w, n0, eng, items, k_found): the minimised Stage 437 template witness of y (S S y) v0 (eKind = ediv), its
    items, and the from-the-end indices of the items whose normal form is S (S S y) (S (S S y)) (discovery)"""
    ys = y if isinstance(y, str) else T.show(y)
    if ys not in _EX:
        yt = T.P(ys); t = expose_sym(yt)
        w = X.witness(t)
        if w is None:
            raise ChainError(f"no template witness for {T.show(t)}")
        k = X.e_kind(t, w)
        if k is None or k[0] != 'ediv':
            raise ChainError("e_kind re-check failed")
        items = k[2]
        found = [i for i, it in enumerate(reversed(items)) if T.nf(it) == exposure_nf(yt)]
        item = items[len(items) - 1 - EXPOSE_K]
        _EX[ys] = dict(w=w, n0=w['n0'], eng=k[1], items=items, k_found=found, item=item, nf_steps=lo_steps(item))
    return _EX[ys]

def lo_steps(t):
    """the number of leftmost-outermost steps from t to its normal form (None past HEAD_CAP)"""
    for n in range(HEAD_CAP + 1):
        u = T.step(t)
        if u is None:
            return n
        t = u
    return None

def mentions(t, atom):
    """t contains the atom (a tree walk over the tuple term)"""
    st = [t]
    while st:
        u = st.pop()
        if isinstance(u, tuple):
            st.append(u[1]); st.append(u[2])
        elif u == atom:
            return True
    return False

def l_of(rd, Z, W):
    """Lean lOf lsym Z W"""
    return [subst(t, {'v0': Z, 'v1': W}) for t in rd['lsym']]

# ---- the chain ----
def chain(j, b, y):
    """the symbolic peel chain from (F(j, b, y1), F(j, b, y2)) to the exposure (see the header)"""
    rd = round_data(y)
    steps = []
    if j == 0:
        steps.append(('reset',))
        j, b = b + 2, b + 1
    steps += [('round', j - 1), ('peel', rd['sW'])]
    for m in range(b, 0, -1):
        steps += [('wsucc', m), ('peel', rd['sW'])]
    steps += [('wzero',), ('peel', WZERO_SLOT), ('expose', EXPOSE_K), ('nf', exposure_nf(y if isinstance(y, tuple) else T.P(y)))]
    return steps

def depth(ch):
    """the counting convention: the number of peel / expose entries (= the INF separation depth)"""
    return sum(1 for s in ch if s[0] in ('peel', 'expose'))

def _follow(y, j, b, ch):
    """follow ch on the real F(j, b, y); returns the log: (kind, head, items, index) per peel / expose, then (nf, term)"""
    rd = round_data(y)
    t = _note(saw2F(j, b, y))
    state = ('F', j, b)                 # what t is: ('F', j, b) | ('spine', Z, items) | ('W', m, Z) | ('Y', Z) | ('item', x)
    log = []
    for s in ch:
        kind = s[0]
        if kind == 'reset':
            assert state[0] == 'F' and state[1] == 0, state
            _, _, bb = state
            u = head_steps(t, 1)
            if u != saw2F(bb + 2, bb + 1, y):
                raise ChainError("reset: wrong reduct")
            t, state = u, ('F', bb + 2, bb + 1)
        elif kind == 'round':
            assert state[0] == 'F' and state[1] == s[1] + 1, (state, s)
            _, jj, bb = state
            Z = saw2F(jj - 1, bb, y)
            u = head_steps(t, 4 + rd['ry'])
            items = l_of(rd, Z, saw2W(bb, y, Z))
            if u != apps(Z, items):
                raise ChainError(f"round: F({jj}, {bb}) reduct is not Z . l(Z, W)")
            t, state = u, ('spine', Z, items, ('W', bb, Z))
        elif kind == 'wsucc':
            assert state[0] == 'W' and state[1] == s[1], (state, s)
            _, m, Z = state
            u = head_steps(t, 2 + rd['ry'])
            items = l_of(rd, Z, saw2W(m - 1, y, Z))
            if u != apps(Z, items):
                raise ChainError(f"wsucc: W({m}) reduct is not Z . l(Z, W({m - 1}))")
            t, state = u, ('spine', Z, items, ('W', m - 1, Z))
        elif kind == 'wzero':
            assert state[0] == 'W' and state[1] == 0, state
            Z = state[2]
            u = head_steps(t, 5)
            items = [app(app(y, app(SS, y)), Z), app(app(y, Z), app(app(y, app(SS, y)), Z))]
            if u != apps(Z, items):
                raise ChainError("wzero: wrong reduct")
            t, state = u, ('spine', Z, items, ('Y', Z))
        elif kind == 'peel':
            assert state[0] == 'spine', state
            _, Z, items, nxt = state
            log.append(('peel', Z, items, s[1]))
            t = items[s[1]]
            if nxt[0] == 'W' and t != saw2W(nxt[1], y, nxt[2]):
                raise ChainError(f"peel: slot {s[1]} is not the W-term")
            if nxt[0] == 'Y' and t != app(app(y, app(SS, y)), nxt[1]):
                raise ChainError(f"peel: slot {s[1]} is not y (S S y) Z")
            state = nxt
        elif kind == 'expose':
            assert state[0] == 'Y', state
            Z = state[1]
            ex = expose_data(y)
            u = head_steps(t, ex['n0'])
            eng = subst(ex['eng'], {'v0': Z}); items = [subst(x, {'v0': Z}) for x in ex['items']]
            if u != apps(eng, items):
                raise ChainError("expose: the real reduct is not the instantiated eKind spine")
            k = s[1]
            if not k < len(items):
                raise ChainError("expose: index out of range")
            x = items[len(items) - 1 - k]
            if mentions(ex['items'][len(items) - 1 - k], 'v0'):
                raise ChainError("expose: the exposure item mentions Z")
            log.append(('expose', eng, items, k))
            t, state = x, ('item', x)
        elif kind == 'nf':
            assert state[0] == 'item', state
            n = T.nf(t)
            if n is None or n != s[1]:
                raise ChainError("nf: the exposure item does not normalise to the claimed normal form")
            log.append(('nf', n))
        else:
            raise ChainError(f"unknown step {s}")
    return log

def check_chain(j, b, nohnf=True):
    """follow chain(j, b, .) on BOTH twins with real head reduction; assert (a) every claimed HeadSteps, (b) every peeled
    head passes the no-hnf test (and the expose head is a template instance), (c) the same aligned index on both
    sides, (d) the final distinct normal forms; returns (nf1, nf2) rendered"""
    ch1, ch2 = chain(j, b, Y1), chain(j, b, Y2)
    if ch1[:-1] != ch2[:-1]:
        raise ChainError("the two twins' chains differ")
    if depth(ch1) != b + 3 + (j == 0):
        raise ChainError("depth law")
    l1, l2 = _follow(Y1, j, b, ch1), _follow(Y2, j, b, ch2)
    for e1, e2 in zip(l1, l2):
        if e1[0] in ('peel', 'expose'):
            _, h1, it1, i1 = e1
            _, h2, it2, i2 = e2
            if i1 != i2:
                raise ChainError("index mismatch")
            if e1[0] == 'peel' and len(it1) != len(it2):
                raise ChainError("peel: unequal lengths")
            # joinable_aligned's index into the aligned tails
            mn = min(len(it1), len(it2))
            a1 = it1[len(it1) - mn:]; a2 = it2[len(it2) - mn:]
            ia = i1 if e1[0] == 'peel' else mn - 1 - i1
            pos1 = i1 if e1[0] == 'peel' else len(it1) - 1 - i1
            pos2 = i2 if e2[0] == 'peel' else len(it2) - 1 - i2
            if a1[ia] != it1[pos1] or a2[ia] != it2[pos2]:
                raise ChainError("alignment")
            if nohnf and not (no_hnf_test(h1) and no_hnf_test(h2)):
                raise ChainError("a peeled head failed the no-hnf test")
    n1, n2 = l1[-1][1], l2[-1][1]
    if n1 == n2:
        raise ChainError("the exposed normal forms coincide")
    return T.show(n1), T.show(n2)

# ---- Lean rendering ----
def _from_end(i, n):
    return n - 1 - i

def lean_plan(j, b):
    """the chain of (j, b) as Lean lemma applications, with item indices (joinable_aligned's index into the aligned
    tails, the from-the-end index, and the human position on each side)"""
    rd1, rd2 = round_data(Y1), round_data(Y2)
    assert (rd1['q'], rd1['sW']) == (rd2['q'], rd2['sW'])
    q = rd1['q']
    e1, e2 = expose_data(Y1), expose_data(Y2)
    n1, n2 = len(e1['items']), len(e2['items'])
    out = [f"-- (j, b) = ({j}, {b}): depth {depth(chain(j, b, Y1))} = b + 3 + [j = 0], "
           f"{len(chain(j, b, Y1))} entries;  h : Joinable (saw2F {j} {b} twin₁) (saw2F {j} {b} twin₂)"]
    jj, bb, d = j, b, 0
    Zs = None
    for s in chain(j, b, Y1):
        k = s[0]
        if k == 'reset':
            out.append(f"  reset   : Joinable.of_headSteps h (.tail (saw2F_reset {b} twin₁) (.refl _)) "
                       f"(.tail (saw2F_reset {b} twin₂) (.refl _))  -- now saw2F {b + 2} {b + 1}")
            jj, bb = b + 2, b + 1
        elif k == 'round':
            Zs = f"saw2F {jj - 1} {bb} twinᵢ"
            out.append(f"  round   : Joinable.of_headSteps h (saw2F_round twinR₁ {jj - 1} {bb}) (saw2F_round twinR₂ {jj - 1} {bb})"
                       f"  -- Zᵢ = {Zs}; items lOf twinLᵢ Zᵢ (saw2W {bb} twinᵢ Zᵢ), length {q}")
            cur = ('W', bb)
        elif k == 'wsucc':
            m = s[1]
            out.append(f"  wsucc   : Joinable.of_headSteps h (saw2W_succ twinR₁ {m - 1} Z₁) (saw2W_succ twinR₂ {m - 1} Z₂)"
                       f"  -- items lOf twinLᵢ Zᵢ (saw2W {m - 1} twinᵢ Zᵢ)")
            cur = ('W', m - 1)
        elif k == 'wzero':
            out.append("  wzero   : Joinable.of_headSteps h (saw2W_zero twin₁ Z₁) (saw2W_zero twin₂ Z₂)"
                       "  -- items [y (S S y) Z, y Z (y (S S y) Z)]")
            cur = ('Y',)
        elif k == 'peel':
            d += 1
            i = s[1]
            n = 2 if cur[0] == 'Y' else q
            what = f"saw2W {cur[1]} twinᵢ Zᵢ (slot sW = wslot)" if cur[0] == 'W' else "twinᵢ (S S twinᵢ) Zᵢ"
            out.append(f"  peel {d:<2} : joinable_aligned (saw2F_noHnf twinR₁ {jj - 1} {bb}) (saw2F_noHnf twinR₂ {jj - 1} {bb}) h (i := {i})"
                       f"  -- position {i} of {n} on both sides, from-end {_from_end(i, n)}; gives {what}")
        elif k == 'expose':
            d += 1
            kk = s[1]; mn = min(n1, n2)
            out.append(f"  expose {d}: eKind_sound (σ := 0 ↦ Zᵢ) twinXᵢ (n₀ = {e1['n0']} / {e2['n0']}) gives "
                       f"HeadSteps (twinᵢ (S S twinᵢ) Zᵢ) (engᵢ · asᵢ) ∧ NoHnf engᵢ, |as| = {n1} / {n2};")
            out.append(f"            joinable_aligned hEng₁ hEng₂ h (i := {mn - 1 - kk})  -- from-end {kk}; position "
                       f"{n1 - 1 - kk} of {n1} (twin₁), {n2 - 1 - kk} of {n2} (twin₂); the item is closed")
        elif k == 'nf':
            out.append(f"  nf      : the items normalise to {T.show(exposure_nf(Y1))}  vs  {T.show(exposure_nf(Y2))};"
                       f" distinct normal forms ⇒ ¬ Joinable (twin_ne style) — contradiction")
    return "\n".join(out)

def _sterm_list(xs):
    return C.lean_list(xs, C.lean_sterm)

def lean_round_decls():
    """the Layer2Round instances of both twins in the Stage 434/437 emitted pattern (twin₁ / twin₂ are the Term defs of
    Universality/Twins.lean; no new Term def)"""
    lines = []
    for ys, y, sub in TWINS:
        r = round_data(ys)
        n = f"twin{sub}"
        lines += [
            f"/-- `{ys}`: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']} -/",
            f"def {n}sym : STerm := {C.lean_sterm(C.sym_parse(ys))}",
            f"def twinL{sub} : List STerm := {_sterm_list(r['lsym'])}",
            f"def twinG{sub} : List STerm := {_sterm_list(r['gsym'])}",
            f"def twinR{sub} : Layer2Round {n} (lOf twinL{sub}) {r['q']} := Layer2Round.ofSym {n} {n}sym twinL{sub} "
            f"twinG{sub} {r['ry']} {r['rH']} {r['q']} {r['sW']} {r['sH']} (by decide) rfl (by decide) (by decide) "
            f"(by decide) rfl (by decide) (by decide) rfl (by decide) (by decide)",
            ""]
    return "\n".join(lines)

def lean_expose_decls():
    """the exposure step's data for Task 2: the symbolic twinᵢ (S S twinᵢ) (var 0) and its minimised template witness
    (eKind (twinXᵢsym) (.plain twinXᵢw) = some (.ediv eng as _) by decide; eKind_sound with σ 0 = Zᵢ)"""
    lines = []
    for ys, y, sub in TWINS:
        ex = expose_data(ys)
        w = ex['w']
        lines += [
            f"/-- `{T.show(expose_sym(y))}`: n₀ = {w['n0']}, {len(w['Ts'])} templates, N = {w['N']}, m = {w['m']}, "
            f"{len(ex['items'])} items; the exposure item is {EXPOSE_K} from the end -/",
            f"def twinX{sub}sym : STerm := {C.lean_sterm(expose_sym(y))}",
            f"def twinX{sub}w : TemplateWitness := {X.lean_witness(w)}",
            ""]
    return "\n".join(lines)

def expose_positions():
    """per twin sub: (n0, |as|, position of the exposure item); and the joinable_aligned index"""
    d = {sub: (expose_data(ys)['n0'], len(expose_data(ys)['items']), len(expose_data(ys)['items']) - 1 - EXPOSE_K)
         for ys, _, sub in TWINS}
    mn = min(v[1] for v in d.values())
    return d, mn - 1 - EXPOSE_K

def lean_expose_literals():
    """the eKind output of the exposure step as Lean literals: twinXᵢeng (the engine prefix), twinXᵢas (its items),
    twinXᵢitem (the closed exposure item, = twinXᵢas.getD pos .S)"""
    pos, ia = expose_positions()
    lines = []
    for ys, y, sub in TWINS:
        ex = expose_data(ys)
        n0, n, p = pos[sub]
        if mentions(ex['item'], 'v0'):
            raise ChainError("the exposure item is not closed")
        lines += [
            f"-- twin{sub}: eKind twinX{sub}sym (.plain twinX{sub}w) = some (.ediv twinX{sub}eng twinX{sub}as _); n₀ = {n0}, "
            f"|as| = {n}; exposure item {EXPOSE_K} from the end = position {p}; joinable_aligned index {ia}",
            f"def twinX{sub}eng : STerm := {C.lean_sterm(ex['eng'])}",
            f"def twinX{sub}as : List STerm := {C.lean_list(ex['items'], C.lean_sterm)}",
            f"def twinX{sub}item : STerm := {C.lean_sterm(ex['item'])}",
            ""]
    return "\n".join(lines)

GENERAL = """\
THE GENERAL PATTERN (Task 2's proof plan; q = 3, sW = 2 for both twins; indices are positions in the item list, which
for the equal-length peels is joinable_aligned's index; 'from-end' counts from the last argument):
  1. j = 0: saw2F_reset b twinᵢ (1 head step) turns the pair into (saw2F (b+2) (b+1) twinᵢ); set j' = b + 2, b' = b + 1.
     j ≥ 1: j' = j, b' = b.  (No induction on j or b is needed: the reset is one case split on j.)
  2. saw2F_round twinRᵢ (j'-1) b' (4 + ry head steps; ry = 5 / 3): Zᵢ · lOf twinLᵢ Zᵢ (saw2W b' twinᵢ Zᵢ),
     Zᵢ = saw2F (j'-1) b' twinᵢ.  Peel slot sW = 2 (from-end 0) by joinable_aligned (saw2F_noHnf twinRᵢ (j'-1) b');
     wslot gives the item saw2W b' twinᵢ Zᵢ.                                                         [peel 1]
  3. The countdown, m = b', b'-1, …, 1: saw2W_succ twinRᵢ (m-1) Zᵢ (2 + ry head steps):
     Zᵢ · lOf twinLᵢ Zᵢ (saw2W (m-1) twinᵢ Zᵢ); peel slot sW = 2 again (same Zᵢ, same NoHnf proof).    [b' peels]
  4. saw2W_zero twinᵢ Zᵢ (5 head steps): Zᵢ · [twinᵢ (S S twinᵢ) Zᵢ, twinᵢ Zᵢ (twinᵢ (S S twinᵢ) Zᵢ)];
     peel slot 0 (from-end 1), giving twinᵢ (S S twinᵢ) Zᵢ.                                         [peel b'+2]
  5. The exposure: eKind_sound for twinXᵢsym = twinᵢ (S S twinᵢ) (var 0) with the template witness twinXᵢw
     (n₀ = 54 / 34 head steps; KFree Zᵢ from saw2F_kfree) gives engᵢ · asᵢ with NoHnf engᵢ, |as₁| = 22, |as₂| = 13;
     joinable_aligned at the item 5 from the end (aligned index min(22, 13) − 1 − 5 = 7; positions 16 / 7).
     That item does not mention var 0 (it is closed), and it normalises to S (S S twinᵢ) (S (S S twinᵢ)).  [peel b'+3]
  6. Distinct normal forms are not joinable (Joinable.steps_nf / NormalForm.steps_eq, decide on the inequality).
  Depth = b' + 3 = b + 3 + [j = 0] = the G7 INF separation depth (L0^{b'+1} = steps 2–3, L1 = step 4, L5 = step 5).
  COUNTING CONVENTION (pinned by test_chain_length_law): depth(chain) = the number of 'peel' and 'expose' entries
  = b + 3 + [j = 0], one per INF level, so it equals G7's law exactly; the full entry count (reset, round, wsucc,
  wzero, nf included) is len(chain) = 2 b + 6 + 3 [j = 0].

THE COUNTDOWN LEMMA (recommended form): for Z₁ Z₂ with NoHnf Zᵢ and KFree Zᵢ,
    saw2W_twin_sep : ∀ m, ¬ Joinable (saw2W m twin₁ Z₁) (saw2W m twin₂ Z₂)
by induction on m with Z₁ Z₂ FIXED (the countdown never changes Zᵢ): case 0 is steps 4–6; case m+1 is
    intro h; apply ih
    have h' := Joinable.of_headSteps h (saw2W_succ twinR₁ m Z₁) (saw2W_succ twinR₂ m Z₂)
    have h'' := joinable_aligned hZ₁ hZ₂ h' (i := 2) (by simp [lOf, twinL₁, twinL₂])   -- both lengths 3, no drop
    -- the aligned items are the slot-2 items, i.e. (lOf twinLᵢ Zᵢ (saw2W m twinᵢ Zᵢ)).getD 2 S = saw2W m twinᵢ Zᵢ
    -- (twinRᵢ.wslot, after simplifying the drop-by-0); rewrite and close with h''
i.e. one rewrite, one peel, the IH: a one-case step with no generalisation.  Why the negative form on bare W-terms:
the W-term is the only thing that changes along the countdown (Zᵢ is a parameter), so the induction hypothesis is
exactly the peeled pair; stating it over `apps Z as` with W in a slot would carry the round list through the
induction for nothing, and the positive one-lower form ("Joinable W(m+1) pair → Joinable W(m) pair") is just the
step lemma, which still needs this induction to reach m = 0.  Then saw2F_twin_sep j b is: (cases j: reset) + round +
peel slot 2 + saw2W_twin_sep b' with Zᵢ = saw2F (j'-1) b' twinᵢ (NoHnf by saw2F_noHnf, KFree by saw2F_kfree).
"""

def main(argv):
    if len(argv) > 1 and argv[1] == 'check':
        J = int(argv[2]) if len(argv) > 2 else 3
        B = int(argv[3]) if len(argv) > 3 else 6
        t0 = time.time()
        for j in range(J + 1):
            for b in range(B + 1):
                print(f"check_chain({j}, {b}): {check_chain(j, b)}", flush=True)
        print(f"ok: j ≤ {J}, b ≤ {B}; {STATS['head_steps']} real head steps, max {STATS['max_nodes']} DAG nodes, "
              f"{time.time() - t0:.1f}s, maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20:.0f} MB")
        return
    if len(argv) > 1 and argv[1] == 'lean':
        print(lean_round_decls()); print(lean_expose_decls()); print(lean_expose_literals()); return
    print("Stage 443: the twin-separation peel chain (python3 probes/stage443_twinsep.py)")
    print()
    for ys, y, sub in TWINS:
        r = round_data(ys); ex = expose_data(ys)
        print(f"twin{sub} = {ys}: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']}")
        for i, t in enumerate(r['lsym']):
            print(f"   l[{i}] = {C.sym_lean_v(t)}")
        print(f"   expose: twin{sub} (S S twin{sub}) Z ->h^{ex['n0']} eng . as, |as| = {len(ex['items'])}; "
              f"items with nf S (S S y) (S (S S y)), from the end: {ex['k_found']}")
        print(f"   exposure item ({EXPOSE_K} from the end, closed, {T.leaves(ex['item'])} leaves; "
              f"{ex['nf_steps']} leftmost-outermost steps to its normal form): {T.show(ex['item'])}")
    print()
    print(GENERAL)
    for jb in ((0, 1), (1, 1), (1, 3), (0, 4), (2, 2)):
        print(lean_plan(*jb)); print()
    print("Concrete check (python3 probes/stage443_twinsep.py check 3 6):")
    main([argv[0], 'check', '3', '6'])
    print()
    print("Lean declarations (python3 probes/stage443_twinsep.py lean):")
    print(lean_round_decls()); print(lean_expose_decls())
    print("Exposure eKind literals for Task 2 (engine, items, item; lean_expose_literals):")
    print(lean_expose_literals())

if __name__ == '__main__':
    main(sys.argv)
