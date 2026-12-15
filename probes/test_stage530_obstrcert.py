# Stage 530 tests: R68 §1.3 obstruction certificates pinned in TwinInvariantObstrCerts.lean. Data: the committed
# fixture probes/stage530_obstrcert_fixture.json (the Stage 529 reviewer's regenerated automata, provenance inside).
# Checked here: the five certificates pass (M), (C), (Y) for both sides, (N) with the reviewer's counts (R68 §1.3
# table: 547 / 710 / 893 / 238 / 1,060 redex matches, 12 / 12 / 10 / 4 / 10 y-rule matches); the mutation control fails
# only (Y), the positive control only (N); dropping any one y-rule transition is caught; the obstruction agrees with the
# deferred separations (no certified blocked member is separated, the positive control is); the blocked members'
# GK iterates and their y-substitutions stay in L(root) without a route; the Lean file on disk is what the emitter
# writes, and every theorem of TwinInvariantObstr*.lean is pinned in Audit.lean.
import os
import re

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage530_obstrcert as O

FX = O.load_fixture()


def test_provenance():
    assert 'reviewer' in FX['provenance'] and 'dumpblk' in FX['provenance']


def test_certificates_pass():
    want = {('b1', 'P3'): (547, 12), ('b1', 'P4'): (710, 12), ('b1', 'P1'): (893, 10), ('b5', 'P3'): (238, 4),
            ('b6', 'P2'): (1060, 10)}
    for c in FX['certs']:
        r = O.check(c)
        assert r['ok'], c['source']
        assert (r['matches'], r['y_matches']) == want[(c['name'], c['pair'])]


def test_controls():
    n = O.check(FX['noy'])
    assert n['mem'] and n['closure_failures'] == 0 and n['root_R'] == 0 and n['y_failures'] == n['y_matches'] == 10
    p = O.check(FX['pos'])
    assert p['mem'] and p['closure_failures'] == 0 and p['y_failures'] == 0 and p['root_R'] > 0
    assert all(r['ok'] for r in O.run_checks(FX).values())


def test_yrule_is_live():
    c = FX['certs'][0]
    ys = [e for e in c['trans'] if e[0] == 1]
    assert ys
    for e in ys:
        r = O.check(dict(c, trans=[x for x in c['trans'] if x != e]))
        assert not r['ok'], e


def test_consistent_with_separations():
    # blocked members are not among the separated ones; the positive control (t1) is separated for P3 (Stage 528)
    sep_terms = {e['t'] for e in D.load_fixture()['sep']}
    assert not {c['term'] for c in FX['certs']} & sep_terms
    assert FX['pos']['term'] == I.load_fixture()['certs']['t1']['term'] and FX['pos']['pair'] == 'P3'


def _subst_applied(t, x):
    """replace every applied y (a y in function position) by x."""
    if not isinstance(t, tuple): return t
    f, a = t
    return (x if f == 'y' else _subst_applied(f, x), _subst_applied(a, x))


def test_reducts_stay_in_root_without_route():
    c = FX['certs'][1]                                    # b1 at P3, K = 1
    out = I.index(c['trans']); tau2 = R5.parse(O.pairs()[c['pair']][1])
    S = D.Store(); u = S.of_tuple(R5.parse(c['term']), 0)
    for k in range(4):
        t = _to(S, u)
        for w in (t, _subst_applied(t, tau2)):
            assert c['root'] in I.run_states(out, w), k
            assert not I.valOf(w, c['sigma'])[3], k
        u = S.dev(u)


def _to(S, v):
    if v == 0: return 'S'
    if v < 0: return 'y'
    return (_to(S, S.F[v]), _to(S, S.X[v]))


def test_lean_file_matches_emitter():
    for path, text in O.build(FX).items():
        assert open(path).read() == text, path


def test_scheme_corollaries_and_rejections_emitted():
    # review n1: per blocked instance a corollary over the hypotheses of sep_of_elim_defer (any C0 with
    # toCtx C0 = back b, sigma = st of the pair's first twin, either side); review n2: b*_rej (one-Y, H-rejected)
    text = O.build(FX)[O.OUT]
    for c in FX['certs']:
        tag = '%s_%s' % (c['name'], c['pair'])
        twin1 = O.PAIR_TWINS[c['pair']][0]
        assert 'theorem noDefer_%s {C₀ L x : GT Nat}' % tag in text
        assert '(hC : TwinEQ.toCtx C₀ = C45.back %s) (h₁ : st %s = σ)' % (c['name'], twin1) in text
    for nm in sorted({c['name'] for c in FX['certs']}):
        assert ('theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false := by decide +kernel'
                % (nm, nm, nm)) in text
    assert 'theorem t1_rej' not in text
    # review n3: the kernel shows only that the emitted table fails (N); "least" is a Python fact
    assert 'least value table is checked in Python' in text


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    names = []
    for f, ns in (('TwinInvariantObstr.lean', 'TwinObstr'), ('TwinInvariantObstrCerts.lean', 'TwinObstrCerts')):
        names += [ns + '.' + m for m in re.findall(r'^theorem (\S+)', open(os.path.join(D.U, f)).read(), re.M)]
    assert len(names) == 50
    for nm in names:
        assert '#guard_msgs in #print axioms %s\n' % nm in audit, nm
    for m in re.finditer(r"'(TwinObstr\S*)' depends on axioms: \[([^\]]*)\]", audit):
        assert set(m.group(2).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
