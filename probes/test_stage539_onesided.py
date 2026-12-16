# Stage 539 tests: R73's one-sided certificates pinned in TwinLemmaBCerts<k>.lean; Lemma B / Pre* / L₀ / Corollary B1
# in TwinLemmaB.lean. Data: the committed fixture probes/stage539_onesided_fixture.json (selected from R73's
# untracked fixtures). Checked here: the fixture holds 64 of the 68 Task 1 items (the 4 left out are the K = 2
# certificates of `ft10`, 35,694–35,696 transitions) and the 52 headline instances; every certificate passes the Stage 537
# one-sided check, the Task 1 ones vacuous and the headline ones with exactly one run state of the forbidden side;
# the controls are rejected; P(τ) of the eight sides computed in Python matches the Lean statement; Lemma B (b) and
# L₀ hold on small random instances; the Lean files on disk are what the emitter writes; every theorem is pinned in
# Audit.lean with axioms within {propext, Quot.sound}.
import os
import random
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O
import stage539_onesided as M

FX = M.load_fixture()
CERTS = [O.unflat(e) for e in FX['certs']]
T1 = [c for c in CERTS if c['group'] == 'task1']
NV = [c for c in CERTS if c['group'] == 'headline']


def test_fixture_selection():
    assert 'Stage 539' in FX['provenance']
    assert len(T1) == 64 and len(NV) == 52
    terms = {c['term'] for c in T1} | {e['term'] for e in FX['excluded']}
    assert len(terms) == 17
    assert len({(c['term'], c['pair']) for c in T1}) == 64
    assert len(FX['excluded']) == 4 and len({e['term'] for e in FX['excluded']}) == 1
    assert all(e['matches'] > M.MAX_MATCHES for e in FX['excluded'])
    assert all(c['matches'] <= M.MAX_MATCHES for c in T1)
    assert [c['matches'] for c in NV] == sorted(c['matches'] for c in NV)
    assert all(c['y_active'] and c['tf_exhaustive'] for c in NV)


def test_certificates_pass():
    for c in CERTS:
        r = O.check(c)
        assert r['ok'], (c['name'], r)
        assert r['matches'] == c['matches']
        assert r['runs_tau'] == (0 if c['group'] == 'task1' else 1)


def test_headline_tau_literally_applied():
    for c in NV:
        _, tb, _, _ = O.sides_of(c['pair'], c['side'])
        t = R5.parse(c['term'])
        tau = R5.parse(tb)

        def occurs(u):
            return u == tau or (u not in ('S', 'y') and (occurs(u[0]) or occurs(u[1])))
        tf, _, _, _ = O.sides_of(c['pair'], c['side'])
        assert occurs(t) and not _unapplied(tau, O.fill(t, R5.parse(tf)))
        assert R5.show(t).count('y') == 1
        assert not A.macc(A.mv(t))


def test_controls_rejected():
    assert not O.check(M.ctl_arg(NV[0]))['ok']
    d, i = M.ctl_drop(T1[0])
    assert not O.check(d)['ok'] and len(d['trans']) == len(T1[0]['trans']) - 1
    assert O.check(dict(T1[0], root=0))['ok'] is False


# ---------------- Pre* and Lemma B in Python ----------------
def steps(t):
    if t in ('S', 'y'): return []
    out = []
    if t[0] not in ('S', 'y') and t[0][0] not in ('S', 'y') and t[0][0][0] == 'S':
        a, b, x = t[0][0][1], t[0][1], t[1]
        out.append(((a, x), (b, x)))
    out += [(f, t[1]) for f in steps(t[0])]
    out += [(t[0], x) for x in steps(t[1])]
    return out


def pre1(v):
    if v in ('S', 'y'): return []
    out = []
    f, x = v
    if f not in ('S', 'y') and x not in ('S', 'y') and f[1] == x[1]:
        out.append(((('S', f[0]), x[0]), f[1]))
    out += [(g, x) for g in pre1(f)]
    out += [(f, g) for g in pre1(x)]
    return out


def pre_star(tau):
    seen = [tau]; todo = [tau]
    while todo:
        u = todo.pop()
        for p in pre1(u):
            if p not in seen: seen.append(p); todo.append(p)
    return seen


def test_pre_star_sides():
    sizes = []
    for p in ('P1', 'P2', 'P3', 'P4'):
        t1, t2, _ = A.pairs()[p]
        for t in (t1, t2):
            P = pre_star(R5.parse(t))
            assert all(u[0] != 'S' and u[0][0] == 'S' for u in P)   # S A' B'
            for u in P:
                assert all(u in steps(q) for q in pre1(u))   # pre1 is sound
            sizes.append(len(P))
    assert sizes == [1, 3, 1, 4, 2, 5, 1, 2]
    text = open(os.path.join(D.U, 'TwinLemmaB.lean')).read()
    assert '= [1, 3, 1, 4, 2, 5, 1, 2] := by decide +kernel' in text


def _reducts(t, nmax=300, lmax=60):
    seen = {t}; todo = [t]
    while todo and len(seen) < nmax:
        u = todo.pop()
        for v in steps(u):
            if v not in seen and R5.size(v) <= lmax:
                seen.add(v); todo.append(v)
    return seen


def _rand(n, rng, leaves=('S', 'S', 'S', 'y')):
    if n == 1: return rng.choice(leaves)
    k = rng.randint(1, n - 1)
    return (_rand(k, rng, leaves), _rand(n - k, rng, leaves))


def _unapplied(tau, u):
    if u == tau: return True
    st = [u]
    while st:
        v = st.pop()
        if v in ('S', 'y'): continue
        if v[1] == tau: return True
        st += [v[0], v[1]]
    return False


def _redex_pat(P, u):
    st = [u]
    while st:
        v = st.pop()
        if v in ('S', 'y'): continue
        if v[0] not in ('S', 'y') and v[0][0] not in ('S', 'y') and v[0][0][0] == 'S' and (v[0][1], v[1]) in P:
            return True
        st += [v[0], v[1]]
    return False


def test_lemma_b_small():
    """Lemma B (b) on random w₀ with finite reduct graphs: no unapplied P element in w₀ ⇒ (τ unapplied in a reduct ⇔
    a reduct has a redex S a b c with b c ∈ P)."""
    rng = random.Random(539)
    taus = [R5.parse(s) for s in ('S S', 'S (S S)', 'S S S', 'S (S S) S', 'S S (S S)')]
    checked = pos = 0
    for _ in range(150):
        w0 = _rand(rng.randint(5, 9), rng)
        G = _reducts(w0, 400, 80)
        if len(G) >= 400: continue
        for tau in taus:
            P = set(pre_star(tau))
            if any(_unapplied(p, w0) for p in P): continue
            lhs = any(_unapplied(tau, u) for u in G)
            rhs = any(_redex_pat(P, u) for u in G)
            assert lhs == rhs, (R5.show(w0), R5.show(tau))
            checked += 1; pos += lhs
    assert checked > 100 and pos > 0


def _sub(v, X):
    return X if v == 'y' else v if v == 'S' else (_sub(v[0], X), _sub(v[1], X))


def _stepsY(v, A_, B_):
    out = []
    if v in ('S', 'y'): return out
    if v[0] == 'y':
        out.append(((A_, v[1]), (B_, v[1])))
    out += [u for u in steps(v) if True]
    seen = set(out)
    out = list(seen | {(f, v[1]) for f in _stepsY(v[0], A_, B_)} | {(v[0], x) for x in _stepsY(v[1], A_, B_)})
    return out


def test_lemma_l0_small():
    """L₀ one step: the S-steps of v[y := τ] are the images of the R_y-steps of v."""
    rng = random.Random(5390)
    t1, t2, _ = A.pairs()['P1']
    tau = R5.parse(t2)
    A_, B_ = tau[0][1], tau[1]
    for _ in range(200):
        v = _rand(rng.randint(3, 8), rng)
        lhs = set(steps(_sub(v, tau)))
        rhs = {_sub(u, tau) for u in _stepsY(v, A_, B_)}
        assert lhs == rhs, R5.show(v)


# ---------------- the Lean files ----------------
def test_lean_files_match_emitter():
    out = M.build(FX)
    assert len(out) >= 2
    for path, text in out.items():
        assert open(path).read() == text, path


def test_separation_theorems_emitted():
    text = ''.join(M.build(FX).values())
    for c in CERTS:
        n1, n2 = A.PAIR_TWINS[c['pair']]
        tag = '%s_%s_%s' % (c['name'], c['pair'], c['side'])
        assert 'theorem sep_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) %s) (fill (TwinEQ.toCtx C0_%s) %s)' % (
            tag, c['name'], n1, c['name'], n2) in text
        assert 'theorem sepB_%s : ¬ Joinable (fill (C45.back %s)' % (tag, c['name']) in text
        kind = 'vac_' if c['group'] == 'task1' else 'runs_'
        assert 'theorem %s%s : ' % (kind, tag) in text
    sep4 = re.findall(r'^theorem (ft\d+)_sep4', text, re.M)
    assert len(sep4) == 16   # 15 frozen + the non-frozen 17th; the excluded term has none
    assert 'theorem ctl_arg_rejected' in text and 'theorem ctl_drop_rejected' in text


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    files = [('TwinLemmaB', 'TwinLemmaB.lean')] + [('TwinLemmaBCerts', os.path.basename(p)) for p in M.build(FX)]
    total = 0
    for ns, f in files:
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in root
        text = open(os.path.join(D.U, f)).read()
        assert 'native_decide' not in text and 'sorry' not in text and 'Classical' not in text
        for m in re.findall(r'^theorem (\S+)', text, re.M):
            assert '#guard_msgs in #print axioms %s.%s\n' % (ns, m) in audit, (ns, m)
            total += 1
    assert total > 10 * len(CERTS)
    for m in re.finditer(r"'(TwinLemmaB\S*)' (depends on axioms: \[([^\]]*)\]|does not depend)", audit):
        if m.group(3):
            assert set(m.group(3).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
