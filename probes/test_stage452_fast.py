# Stage 452 tests: the committed test sets (engine-state pairs, Theorem S'; the 1,262-row argument-difference
# regression set) and the (0, K) fast lane of DESC-GF. Every `separated` rests on a certificate re-checked by
# stage447_sep.check (through stage449_desc.recheck); every `convertible` on a replayed witness.
import json
import os
import re

import pytest

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage451_join as J
import stage452_fast as F
import stage452_sets as T

HERE = os.path.dirname(os.path.abspath(__file__))
PROTO = os.path.join(HERE, 'prototypes', 'stage452')
ENGINE = os.path.join(PROTO, 'engine.txt')
REGRESS = os.path.join(PROTO, 'regress.txt')
LEAN = os.path.join(HERE, '..', 'CombinatorCalculusPlayground')
STRESS = 'K-recur:y29;s0=(1,1);n=2;p=1;2.2~1.2:'                # Q19's stress case: undecided by DESC-GF at round 2
CHEAP_ENGINE = 'K-recur:y29;s0=(1,1);n=1;p=1;0.1~2.2:'          # separates at (0, 4), ~3 s


def _row(path, prefix):
    hits = [(P.parse(a), P.parse(b), lab) for a, b, lab in P.read_set(path) if lab.startswith(prefix)]
    assert len(hits) == 1, prefix
    return hits[0]


@pytest.fixture(scope='module')
def stress():
    t, u, _ = _row(ENGINE, STRESS)
    return t, u, F.desc_gf_fast_dovetail(t, u, 1)


# --- the sets ---------------------------------------------------------------------------------------------------------
def test_kernel_ys_are_read_from_lean():
    ys = T.kernel_ys()
    names = [y.name for y in ys]
    assert len(names) == len(set(names)) == 84                  # 40 Sawtooth2Y + holdY, compY + 42 certificate-file y
    assert {'y29', 'y30', 'holdY', 'compY', 'yC00', 'yU14', 'yX03'} <= set(names)
    by = {y.name: y for y in ys}
    assert P.show(by['holdY'].term) == 'S (S (S (S S))) S'
    assert P.show(by['y00'].term) == 'S S S (S S)'
    assert P.show(by['compY'].term) == 'S S S (S (S S) (S S))'  # saw2c = S (S S) (S S)
    assert (by['holdY'].round, by['holdY'].slots) == ('holdRound', 'holdSlots')
    assert (by['y29'].round, by['y29'].slots) == ('y29R', 'y29S')


def test_kernel_ys_round_and_slots_share_l_and_q():
    by = {y.name: y for y in T.kernel_ys()}
    assert (by['y29'].l, by['holdY'].l, by['holdY'].q, by['compY'].q) == ('(lOf y29l)', 'holdL', 3, 5)
    assert all(y.l == '(lOf %sl)' % y.name for y in by.values() if y.name not in ('holdY', 'compY'))


def _fake_lean(tmp_path, text):
    d = tmp_path / 'U'
    d.mkdir()
    (d / 'A.lean').write_text(text)
    return str(d)


def test_kernel_ys_rejects_mismatched_l_q(tmp_path):
    d = _fake_lean(tmp_path, 'def yA : Term := app S S\n'
                             'def yAR : Layer2Round yA (lOf yAl) 3 := x\n'
                             'theorem yAS : Layer2Slots yA (lOf yAl) 4 := x\n')
    with pytest.raises(ValueError, match='Layer2Round'):
        T.kernel_ys(d)


def test_kernel_ys_rejects_duplicate_term_def(tmp_path):
    d = _fake_lean(tmp_path, 'def yA : Term := app S S\ndef yA : Term := S\n'
                             'def yAR : Layer2Round yA (lOf yAl) 3 := x\n'
                             'theorem yAS : Layer2Slots yA (lOf yAl) 3 := x\n')
    with pytest.raises(ValueError, match='duplicate def'):
        T.kernel_ys(d)


def test_kernel_ys_accepts_a_matching_fake(tmp_path):
    d = _fake_lean(tmp_path, 'def yA : Term := app S S\n'
                             'def yAR : Layer2Round yA (lOf yAl) 3 := x\n'
                             'theorem yAS : Layer2Slots yA (lOf yAl) 3 := x\n')
    (y,) = T.kernel_ys(d)
    assert (y.name, P.show(y.term), y.round, y.slots, y.l, y.q) == ('yA', 'S S', 'yAR', 'yAS', '(lOf yAl)', 3)


def test_engine_set_regenerates_the_committed_file():
    assert T.render(T.engine_rows(), 'engine') == open(ENGINE).read()


def test_regression_set_regenerates_the_committed_file():
    assert T.render(T.regression_rows(), 'regress') == open(REGRESS).read()


def test_regression_set_is_q19s_1262_pairs_in_order():
    ours = [(a, b) for a, b, _ in P.read_set(REGRESS)]
    q19 = [(a, b) for s in ('q19.txt', 'q19n.txt', 'q19d.txt', 'q19i.txt')
           for a, b, _ in P.read_set(os.path.join(PROTO, s))]
    assert len(ours) == 1262 and ours == q19


def test_engine_set_contains_q19s_y29_rows():
    ours = {(a, b) for a, b, _ in P.read_set(ENGINE)}
    q19 = [(a, b) for a, b, _ in P.read_set(os.path.join(PROTO, 'q19k_y29.txt'))]
    assert len(q19) == 15 and all(p in ours for p in q19)


def _lean_decls():
    names = set()
    for root, _, files in os.walk(LEAN):
        for f in files:
            if f.endswith('.lean'):
                for m in re.finditer(r"^(?:private |protected )?(?:theorem|lemma|def|abbrev) ([^\s:({\[]+)",
                                     open(os.path.join(root, f)).read(), re.M):
                    names.add(m.group(1))
    return names


def _lemmas(label):
    m = re.fullmatch(r'(.*):([^:]+) \[(kernel|kernel\+comp)\]', label)
    assert m, label
    return [re.sub(r'\(.*\)$', '', x) for x in m.group(2).split('+')], m.group(3)


def test_every_engine_row_is_labelled_with_its_kernel_theorem():
    decls = _lean_decls()
    rows = P.read_set(ENGINE)
    assert len(rows) == 84 * 15
    for a, b, lab in rows:
        lemmas, cls = _lemmas(lab)
        assert cls == 'kernel' and lemmas == ['saw2_no_recurrence'], lab
        r, s = re.search(r'saw2_no_recurrence\((\w+),(\w+)\)', lab).groups()
        assert r in decls and s in decls, lab


def test_every_regression_row_names_existing_lean_lemmas():
    decls = _lean_decls()
    classes = set()
    for a, b, lab in P.read_set(REGRESS):
        lemmas, cls = _lemmas(lab)
        classes.add(cls)
        assert lemmas and all(x in decls for x in lemmas), lab
        if cls == 'kernel':
            assert len(lemmas) == 1, lab                          # a single kernel theorem applied to the exact pair
    assert classes == {'kernel', 'kernel+comp'}


def test_engine_rows_are_the_lean_stream_states():
    assert [T.st((1, 1), n) for n in range(6)] == [(1, 1), (0, 1), (2, 2), (1, 2), (0, 2), (3, 3)]
    t, u, _ = _row(ENGINE, STRESS)
    y = {y.name: y.term for y in T.kernel_ys()}['y29']
    assert t == T.saw2F(3, 2, y) and u == T.saw2F(2, 2, y)       # saw2E y29 (2,2), saw2E y29 (1,2)


# --- the fast lane: schedule ------------------------------------------------------------------------------------------
def test_schedule_strictly_increasing():
    ks = [F.fast_K(B) for B in range(1, 8)]
    caps = [F.fast_bounds(B) for B in range(1, 8)]
    assert ks[0] == 6 and all(x < y for x, y in zip(ks, ks[1:]))
    for f in ('gf_max_states', 'gf_max_trans', 'gf_max_configs'):
        v = [getattr(c, f) for c in caps]
        assert all(x < y for x, y in zip(v, v[1:])), f


# --- the stress case --------------------------------------------------------------------------------------------------
def test_stress_case_separates_by_the_fast_lane_at_round_1(stress):
    t, u, r = stress
    assert r.verdict == 'separated'
    assert (r.stats['round'], r.stats['phase'], r.stats['fast_K']) == (1, 'GF-fast', 6)
    assert r.cert.path == () and r.cert.leaf['kind'] == 'GF-root' and r.cert.leaf['level'] == 'GF0.6'
    assert D.recheck(r.cert.to_json(), t, u)


def test_stress_case_is_not_separated_by_desc_gf_round_1():
    t, u, _ = _row(ENGINE, STRESS)
    assert G.desc_gf_dovetail(t, u, 1).verdict == 'undecided'


def test_join_fast_dovetail_on_an_engine_row():
    t, u, _ = _row(ENGINE, CHEAP_ENGINE)
    r = F.desc_gf_join_fast_dovetail(t, u, 1)
    assert r.verdict == 'separated' and r.stats['phase'] == 'GF-fast' and r.stats['fast_K'] == 4
    assert 'join' in r.stats and D.recheck(r.cert.to_json(), t, u)


# --- corrupted certificates are rejected; the fast lane never returns an unchecked separation --------------------------
def test_corrupted_certificates_rejected():
    t, u, _ = _row(ENGINE, CHEAP_ENGINE)                        # a 1,346-state certificate (the stress one: 11,494)
    r = F.desc_gf_fast_dovetail(t, u, 1)
    assert D.recheck(r.cert.to_json(), t, u)
    obj = json.loads(r.cert.to_json())
    bad = []
    o = json.loads(json.dumps(obj)); o['leaf']['q2'] = o['leaf']['q1']; bad.append(o)
    o = json.loads(json.dumps(obj)); o['leaf']['trans'] = o['leaf']['trans'][1:]; bad.append(o)
    o = json.loads(json.dumps(obj)); o['leaf']['reach'] = o['leaf']['reach'] + [[o['leaf']['q1'], o['leaf']['q2']]]; bad.append(o)
    o = json.loads(json.dumps(obj)); o['t'], o['u'] = o['u'], o['t']; bad.append(o)
    for o in bad:
        assert not D.recheck(json.dumps(o), t, u)
    assert not D.recheck(r.cert.to_json(), u, t)                # bound to its own pair


def test_fast_lane_fails_fast_when_the_checker_rejects(monkeypatch):
    t, u, _ = P.read_set(REGRESS)[0]
    t, u = P.parse(t), P.parse(u)
    monkeypatch.setattr(P, 'check', lambda *a: False)
    with pytest.raises(AssertionError):
        F.desc_gf_fast_dovetail(t, u, 1)


# --- the regression sample still separates ----------------------------------------------------------------------------
REG_SAMPLE = list(range(0, 1262, 97)) + [282]                    # 282: F 0 0 S S vs F 0 0 S (S S) (Q19: round 2)


def test_regression_sample_row_282_is_the_round_2_shape():
    a, b, lab = P.read_set(REGRESS)[282]
    F00 = 'S (S S) (S S) (S S (S (S S) (S S))) S'               # SClass.F 0 0 = c (S S c) S
    assert (a, b) == (F00 + ' S S', F00 + ' S (S S)') and lab.startswith('N-peel:F00')


@pytest.mark.parametrize('i', REG_SAMPLE)
def test_regression_sample_separates(i):
    a, b, lab = P.read_set(REGRESS)[i]
    t, u = P.parse(a), P.parse(b)
    r = F.desc_gf_join_fast_dovetail(t, u, 2)
    assert r.verdict == 'separated', lab
    assert D.recheck(r.cert.to_json(), t, u), lab


# --- convertible controls never separate ------------------------------------------------------------------------------
def _controls():
    recs = J.load(os.path.join(HERE, 'prototypes', 'stage451', 'join_controls.jsonl.gz'))
    rows = {s: P.read_set(s) for s in ('ctrl', 'joinedctrl')}
    out = [(rows[r['set']][r['i']], r['set'], r['i']) for r in recs if r['set'] in rows and r['joined']]
    assert len(out) == 538
    return out


CTRL_SAMPLE = [('joinedctrl', 0), ('joinedctrl', 80), ('joinedctrl', 149), ('ctrl', 0), ('ctrl', 2), ('ctrl', 9)]


@pytest.mark.parametrize('s, i', CTRL_SAMPLE)
def test_controls_never_separate(s, i):
    (a, b, lab), = [row for row, s2, i2 in _controls() if (s2, i2) == (s, i)]
    t, u = P.parse(a), P.parse(b)
    r = F.desc_gf_fast_dovetail(t, u, 1)
    assert r.verdict != 'separated', lab
    rj = F.desc_gf_join_fast_dovetail(t, u, 1)
    assert rj.verdict == 'convertible' and rj.stats['phase'] == 'JOIN', lab
    assert D.recheck(rj.cert.to_json(), t, u)


# --- determinism, containment, CLI ------------------------------------------------------------------------------------
def test_determinism():
    t, u, _ = _row(ENGINE, CHEAP_ENGINE)
    r1, r2 = F.desc_gf_fast_dovetail(t, u, 1), F.desc_gf_fast_dovetail(t, u, 1)
    assert r1.cert.to_json() == r2.cert.to_json() and r1.stats['fast'] == r2.stats['fast']


def test_fast_lane_falls_back_to_desc_gf():
    # a pair the fast lane does not separate gets exactly desc_gf's round-B verdict (containment of DESC-GF)
    t, u = P.parse('S S (S S) S S'), P.parse('S S (S S S) S')     # a term vs a reduct (convertible)
    r, r0 = F.desc_gf_fast(t, u, 1), G.desc_gf(t, u, G.bounds_for(1))
    assert r.verdict == r0.verdict == 'convertible' and r.cert.to_json() == r0.cert.to_json()


def test_skip_completed_rungs_across_rounds():
    t, u, _ = _row(ENGINE, CHEAP_ENGINE)
    done = set()
    g = F.fast_pass(t, u, 1, done)
    assert g.verdict == 'separated' and done == {0, 1, 2, 3}     # (0, 0..3) completed and merged, so never re-run


def test_cli_run(tmp_path):
    out = str(tmp_path / 'f.jsonl')
    F.main(['run', ENGINE, out, '1', '--start', str([lab for _, _, lab in P.read_set(ENGINE)].index(
        [lab for _, _, lab in P.read_set(ENGINE) if lab.startswith(CHEAP_ENGINE)][0])), '--count', '1'])
    recs = [json.loads(x) for x in open(out)]
    assert len(recs) == 1 and recs[0]['verdict'] == 'separated' and recs[0]['checked'] is True
    assert recs[0]['phase'] == 'GF-fast' and recs[0]['fast_K'] == 4 and recs[0]['round'] == 1
