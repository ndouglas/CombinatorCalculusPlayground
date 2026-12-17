# Stage 550 tests: R79's 13 H₂ separations at Θ(S (S (S S) S), S) pinned in TwinH2Theta.lean. Data: the committed
# fixture probes/stage550_h2theta_fixture.json (selected from R79's untracked certificates). Checked here: the fixture
# holds one certificate per H₁-failing context (the 13 of R78 review m1), all H-rejected one-hole contexts; every
# certificate passes the one-sided check, vacuously (τ² has no run state); the sides are Θ₁ / Θ₂ at X = S (S (S S) S),
# Y = S; the controls are rejected ((A) for ctl_arg); the twin-freeness labels follow R79 review n4; the Lean file on
# disk is what the emitter writes; every theorem is pinned in Audit.lean with axioms within {propext, Quot.sound}.
import os
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O
import stage550_h2theta as M

FX = M.load_fixture()
CERTS = [O.unflat(e) for e in FX['certs']]
LEAN = os.path.join(D.U, 'TwinH2Theta.lean')


def test_sides_are_theta():
    assert R5.show(M.T1) == 'S (S (S S) S) (S (S (S (S S) S)) S)'
    assert R5.show(M.T2) == 'S (S S (S (S (S (S S) S)) S)) (S (S S (S (S (S S) S))) S)'
    assert R5.size(M.T1) == 12 and R5.size(M.T2) == 19
    assert A.mv(M.T1) == A.mv(M.T2) == 4


def test_fixture_selection():
    assert 'Stage 550' in FX['provenance']
    assert [c['name'] for c in CERTS] == ['k%d' % i for i in range(13)]
    assert [R5.parse(c['term']) for c in CERTS] == [M.ctx(s) for s in M.CONTEXTS13]
    assert {c['i'] for c in CERTS if c['tf_capped']} == {4, 5, 6, 7, 10}
    for c in CERTS:
        t = R5.parse(c['term'])
        assert R5.show(t).count('y') == 1 and A.one_y(t) and not A.macc(A.mv(t))


def test_certificates_pass_vacuously():
    for c in CERTS:
        r = M.check(c)
        assert r['ok'], (c['name'], r)
        assert r['runs_tau'] == 0 and r['matches'] == c['matches']


def test_check_is_not_trivial():
    k0 = CERTS[0]
    assert not M.check(dict(k0, root=0))['ok']
    ca, qt = M.ctl_arg(k0)
    r = M.check(ca)
    assert not r['ok'] and not r['A'] and r['runs_tau'] == 1
    d, i = M.ctl_drop(k0)
    assert not M.check(d)['ok'] and len(d['trans']) == len(k0['trans']) - 1
    assert all(M.run_checks(FX)[k]['ok'] for k in ('ctl_arg', 'ctl_drop'))


def test_lean_file_matches_emitter():
    out = M.build(FX)
    assert list(out) == [LEAN]
    assert open(LEAN).read() == out[LEAN]


def test_theorems_emitted_and_labels():
    text = open(LEAN).read()
    for c in CERTS:
        nm = c['name']
        assert 'theorem sep_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) τ₁) (fill (TwinEQ.toCtx C0_%s) τ₂) :=\n' \
               '  TwinPStar.not_joinable_of_oneOK₂ pside₂ kfree₁ %s_rej n_%s one_%s' % (nm, nm, nm, nm, nm, nm) in text
        assert 'theorem vac_%s : ' % nm in text and 'theorem h2_%s : ' % nm in text
    assert text.count('only capped (TF₁ / TF₂ at 20,000 reducts)') == 5
    assert text.count('twin-free (TF₁ / TF₂ exhaustive)') == 8
    assert 'twin-free, ¬H₁' not in text
    assert 'theorem tt : TwinTT.TT τ₁ τ₂ :=\n  TwinTT.tt_theta' in text
    assert 'def τ₁ : Term := TwinSchemas.Θ₁ X S' in text and 'def τ₂ : Term := TwinSchemas.Θ₂ X S' in text
    assert re.search(r'^theorem sep_all :', text, re.M)
    for ctl in ('ctl_k0_H1', 'ctl_arg_argFree', 'ctl_arg_rejected', 'ctl_drop_rejected'):
        assert re.search(r'^theorem %s : .* = false := by decide \+kernel' % ctl, text, re.M), ctl


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert 'import CombinatorCalculusPlayground.Universality.TwinH2Theta\n' in audit
    assert 'import CombinatorCalculusPlayground.Universality.TwinH2Theta\n' in root
    text = open(LEAN).read()
    assert 'native_decide' not in text and 'sorry' not in text and 'Classical' not in text
    names = re.findall(r'^theorem (\S+)', text, re.M)
    assert len(names) > 13 * 10
    for m in names:
        assert '#guard_msgs in #print axioms TwinH2Theta.%s\n' % m in audit, m
    for m in re.finditer(r"'(TwinH2Theta\.\S+)' (depends on axioms: \[([^\]]*)\]|does not depend)", audit):
        if m.group(3):
            assert set(m.group(3).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
