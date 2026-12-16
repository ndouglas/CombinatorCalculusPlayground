# Stage 537 tests: one-sided certificates (R72 §1.3) pinned in TwinPStarCerts.lean; Lemma P* / Theorem A* / C74 in
# TwinPStar.lean. Data: the committed fixture probes/stage537_onesided_fixture.json (fc-regenerated certificates).
# Checked here: the fixture holds the declared instances (three pinned in Stage 535, seven not), every certificate
# passes the one-sided check ((M) for the pure filling, (C), no run state of the forbidden side as an argument or the
# root) on an H-rejected context with a forbidden side of M value 4; mutations are rejected; the C74 control is
# rejected for the right reason; Lemma P* holds on bounded reduct graphs of the instances and fails on the H-accepted
# control; the Lean file on disk is what the emitter writes; every theorem of TwinPStar.lean / TwinPStarCerts.lean is
# pinned in Audit.lean with axioms within {propext, Quot.sound}.
import os
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O

FX = O.load_fixture()
CERTS = [O.unflat(e) for e in FX['certs']]


def test_fixture_instances():
    assert 'Stage 537' in FX['provenance'] and 'fc' in FX['provenance']
    assert [(c['term'], c['pair'], c['side']) for c in CERTS] == O.INSTANCES
    pinned = [c for c in CERTS if c['pinned535']]
    assert len(pinned) == 3 and len(CERTS) - len(pinned) >= 3
    pin = O.pinned535()
    for c in CERTS:
        assert c['pinned535'] == pin.get((R5.parse(c['term']), c['pair']))
        assert c['matches'] == O.check(c)['matches']


def test_certificates_pass():
    for c in CERTS:
        r = O.check(c)
        assert r['ok'], (c['name'], r)
        assert r['runs_tau'] == 0   # vacuous: the forbidden side has no run (R72 review n1)


def test_mutations_rejected():
    c = CERTS[0]
    # another pair: the certificate is not one for the other pair's pure filling
    other = {'P1': 'P2', 'P2': 'P1', 'P3': 'P1', 'P4': 'P1'}[c['pair']]
    assert not O.check(dict(c, pair=other))['ok']
    # a dropped transition breaks (M) or (C) somewhere
    broken = sum(not O.check(dict(c, trans=c['trans'][:i] + c['trans'][i + 1:]))['ok'] for i in range(len(c['trans'])))
    assert broken > 0
    # the root moved to a non-accepting state breaks (M)
    assert not O.check(dict(c, root=0))['ok']


def test_c74_control():
    c = O.c74_control()
    r = O.c74_check(c)
    assert r['mem'] and r['closure_failures'] == 0 and not r['A'] and r['matches'] == 0
    t = R5.parse(c['term'])
    assert A.mv(t) == 1 and not A.macc(A.mv(t))


def _steps(t):
    if t == 'S': return []
    out = []
    if t[0] != 'S' and t[0][0] != 'S' and t[0][0][0] == 'S':
        a, b, x = t[0][0][1], t[0][1], t[1]
        out.append(((a, x), (b, x)))
    out += [(f, t[1]) for f in _steps(t[0])]
    out += [(t[0], x) for x in _steps(t[1])]
    return out


def _unapplied(tau, u):
    if u == tau: return True
    stack = [u]
    while stack:
        v = stack.pop()
        if v == 'S': continue
        if v[1] == tau: return True
        stack += [v[0], v[1]]
    return False


def _reducts(t, nmax=300, lmax=60):
    seen = {t}; todo = [t]
    while todo and len(seen) < nmax:
        u = todo.pop()
        for v in _steps(u):
            if v not in seen and R5.size(v) <= lmax:
                seen.add(v); todo.append(v)
    return seen


def test_lemma_pstar_bounded():
    for c in CERTS:
        t = R5.parse(c['term'])
        tf, tb, _, _ = O.sides_of(c['pair'], c['side'])
        tau = R5.parse(tb)
        for u in _reducts(O.fill(t, tau)):
            assert _unapplied(tau, u)
        for u in _reducts(O.fill(t, R5.parse(tf)), nmax=100):
            assert not _unapplied(tau, u)   # H_s on the explored part


def test_haccepted_control():
    t1, _, _ = A.pairs()['P1']
    tau = R5.parse(t1)
    ctx = R5.parse('y S S')
    assert A.macc(A.mv(ctx))
    u = O.fill(ctx, tau)
    assert any(not _unapplied(tau, v) for v in _steps(u))


def test_lean_file_matches_emitter():
    out = O.build(FX)
    for path, text in out.items():
        assert open(path).read() == text, path


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    total = 0
    for ns, f in (('TwinPStar', 'TwinPStar.lean'), ('TwinPStarCerts', 'TwinPStarCerts.lean')):
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in root
        text = open(os.path.join(D.U, f)).read()
        assert 'native_decide' not in text and 'sorry' not in text and 'Classical' not in text
        for m in re.findall(r'^theorem (\S+)', text, re.M):
            assert '#guard_msgs in #print axioms %s.%s\n' % (ns, m) in audit, (ns, m)
            total += 1
    assert total > 8 * len(CERTS)
    for m in re.finditer(r"'(TwinPStar\S*)' depends on axioms: \[([^\]]*)\]", audit):
        assert set(m.group(2).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)


def test_separation_theorems_emitted():
    text = ''.join(O.build(FX).values())
    for c in CERTS:
        n1, n2 = A.PAIR_TWINS[c['pair']]
        assert 'theorem sep_%s_%s_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) %s) (fill (TwinEQ.toCtx C0_%s) %s)' % (
            c['name'], c['pair'], c['side'], c['name'], n1, c['name'], n2) in text


def test_vacuity_ties_and_toy_emitted():
    text = ''.join(O.build(FX).values())
    for c in CERTS:
        nm, tag = c['name'], '%s_%s_%s' % (c['name'], c['pair'], c['side'])
        _, _, _, nb = O.sides_of(c['pair'], c['side'])
        assert 'theorem vac_%s : TwinPPA.runsT (TwinPPA.tlit T2_%s) (ofT %s) = [] := by decide +kernel' % (tag, tag, nb) in text
        assert 'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide' % (nm, nm, nm) in text
        assert 'theorem %s_oneY : TwinGK.oneYP %s = true := by decide +kernel' % (nm, nm) in text
        assert 'theorem sepB_%s : ¬ Joinable (fill (C45.back %s)' % (tag, nm) in text
        assert R5.show(R5.parse(c['term'])).count('y') == 1
    for name in ('toy_runs', 'toy_one', 'toy_H1', 'toy_mut', 'toy_root'):
        assert 'theorem %s ' % name in text
