# Stage 541 tests: R74's Task 2 one-sided certificates pinned in TwinPropNCerts<k>.lean with kernel non-vacuity.
# Data: the committed fixture probes/stage541_onesided_fixture.json (selected from R74's untracked fixtures). Checked
# here: the fixture holds the 8 persistent, 40 created-once, 1 Pre*-element, 2 SX and 3 extra certificates; every
# certificate passes the Stage 537 one-sided check with exactly one run state of the forbidden side (ft10 items
# vacuous); the non-vacuity paths follow red1 (the Python mirror of TwinPropN.red1, itself checked against an
# independent one-step reducer) to pairwise distinct proper reducts containing tau_s, never unapplied, and tau_s is
# fresh except in the SX family; the persistent instances keep tau_s at depth >= 7 in >= 11 reducts; the controls
# are rejected; the Lean files on disk are what the emitter writes; every theorem is pinned in Audit.lean with axioms
# within {propext, Quot.sound}.
import os
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O
import stage539_onesided as M
import stage541_onesided as N

FX = N.load_fixture()
CERTS = [O.unflat(e) for e in FX['certs']]
BY = {g: [c for c in CERTS if c['group'] == g] for g in ('pt', 'co', 'pe', 'sx', 'ex', 'ft')}


def test_fixture_selection():
    assert 'Stage 541' in FX['provenance']
    assert [len(BY[g]) for g in ('pt', 'co', 'pe', 'sx', 'ex')] == [8, 40, 1, 2, 3]
    assert len(BY['ft']) == len(N.FT10_TAKE)
    assert sorted((c['pair'], c['side']) for c in BY['pt']) == sorted((p, s) for p in A.PAIRS for s in ('H1', 'H2'))
    assert len({(c['term'], c['pair'], c['side']) for c in CERTS}) == len(CERTS)
    assert all(c['source'] != 'r73' for c in CERTS)
    for g in ('pt', 'co'):
        assert [c['matches'] for c in BY[g]] == sorted(c['matches'] for c in BY[g])


def test_certificates_pass():
    for c in CERTS:
        r = O.check(c)
        assert r['ok'], (c['name'], r)
        assert r['matches'] == c['matches']
        assert r['runs_tau'] == (0 if c['group'] == 'ft' else 1)
        assert r['h_rejected']


def _start_tau(c):
    tf, tb, _, _ = O.sides_of(c['pair'], c['side'])
    return O.fill(R5.parse(c['term']), R5.parse(tf)), R5.parse(tb)


def _steps_indep(t):
    """an independent one-step reducer (set semantics)."""
    if t in ('S', 'y'): return set()
    out = set()
    if not isinstance(t[0], str) and not isinstance(t[0][0], str) and t[0][0][0] == 'S':
        a, b, x = t[0][0][1], t[0][1], t[1]
        out.add(((a, x), (b, x)))
    out |= {(f, t[1]) for f in _steps_indep(t[0])}
    out |= {(t[0], x) for x in _steps_indep(t[1])}
    return out


def test_red1_matches_independent_reducer():
    for c in BY['pt'] + BY['co'][:5]:
        start, _ = _start_tau(c)
        seen, i = [start], 0
        while i < len(seen) and i < 60:
            u = seen[i]; i += 1
            r = N.red1(u)
            assert set(r) == _steps_indep(u)
            seen += [v for v in r if v not in seen][:3]
        assert i > 10


def test_nonvacuity_paths():
    for c in CERTS:
        if c['group'] == 'ft':
            continue
        start, tau = _start_tau(c)
        ws = [N.follow(start, p) for p in c['nv_paths']]
        assert ws and all(w is not None and w != start for w in ws)
        assert len(set(ws)) == len(ws)
        assert all(N.has_sub(tau, w) and not N.unapplied(tau, w) for w in ws)
        assert c['fresh'] == (c['group'] != 'sx') == (not N.has_sub(tau, start))


def test_persistent_many_reducts():
    for c in BY['pt']:
        assert len(c['nv_paths']) >= 11 and max(len(p) for p in c['nv_paths']) >= 7
    for c in BY['co'] + BY['pe']:
        assert len(c['nv_paths']) == 1 and len(c['nv_paths'][0]) == 1


def test_controls_rejected():
    pt = BY['pt'][0]
    assert not O.check(M.ctl_arg(pt))['ok']
    d, i = M.ctl_drop(pt)
    assert not O.check(d)['ok'] and len(d['trans']) == len(pt['trans']) - 1


# ---------------- the Lean files ----------------
def test_lean_files_match_emitter():
    out = N.build(FX)
    assert len(out) >= 2
    for path, text in out.items():
        assert open(path).read() == text, path


def test_theorems_emitted():
    text = ''.join(N.build(FX).values())
    for c in CERTS:
        n1, n2 = A.PAIR_TWINS[c['pair']]
        tag = '%s_%s_%s' % (c['name'], c['pair'], c['side'])
        assert 'theorem sep_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) %s) (fill (TwinEQ.toCtx C0_%s) %s)' % (
            tag, c['name'], n1, c['name'], n2) in text
        assert 'theorem sepB_%s : ¬ Joinable (fill (C45.back %s)' % (tag, c['name']) in text
        if c['group'] == 'ft':
            assert 'theorem vac_%s : ' % tag in text
        else:
            assert 'theorem runs_%s : ' % tag in text and 'theorem nv_%s : ' % tag in text
            assert ('theorem fresh_%s : ' % tag in text) == c['fresh']
    for t in ('ctl_arg_rejected', 'ctl_drop_rejected', 'ctl_nv'):
        assert 'theorem %s ' % t in text


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    total = 0
    for p in N.build(FX):
        f = os.path.basename(p)
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in root
        text = open(p).read()
        assert 'native_decide' not in text and 'sorry' not in text and 'Classical' not in text
        for m in re.findall(r'^theorem (\S+)', text, re.M):
            assert '#guard_msgs in #print axioms TwinPropNCerts.%s\n' % m in audit, m
            total += 1
    assert total > 10 * len(CERTS)
    for m in re.finditer(r"'(TwinPropNCerts\S*)' (depends on axioms: \[([^\]]*)\]|does not depend)", audit):
        if m.group(3):
            assert set(m.group(3).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
