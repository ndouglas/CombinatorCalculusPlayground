# Stage 452 Task 3 tests: lift_arg with a GF function part (stage452_fast.lift_arg_gf, desc_gf_lift, lift='gf').
# The default path (stage449_desc.lift_arg, desc_g0, desc_gf, desc_gf_fast_dovetail without lift=) must stay byte
# identical (reference written by the pre-Task-3 code: prototypes/stage452/lift_ref.jsonl.gz); every separation made
# with a GF function part is re-checked by stage447_sep.check (stage452_fast.recheck), and convertible pairs never
# separate.
import gzip
import json
import os

import pytest

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage451_join as J
import stage452_fast as F
import stage452_lift as L

HERE = os.path.dirname(os.path.abspath(__file__))
REGRESS = os.path.join(HERE, 'prototypes', 'stage452', 'regress.txt')
F00S = 'S (S S) (S S) (S S (S (S S) (S S))) S S'               # SClass.F 0 0 applied to S: an F-engine head
B1 = G.bounds_for(1)


def _ref():
    with gzip.open(L.REF, 'rt') as f:
        return [json.loads(x) for x in f]


def _sample(i):
    a, b, lab = P.read_set(L.SAMPLE)[i]
    return P.parse(a), P.parse(b), lab


def _regress(i):
    a, b, lab = P.read_set(REGRESS)[i]
    return P.parse(a), P.parse(b), lab


# --- the default path is byte identical -------------------------------------------------------------------------------
def test_sample_file_is_the_generator_output():
    rows = P.read_set(L.SAMPLE)
    assert len(rows) == 33 == len(_ref())
    assert [(P.parse(a), P.parse(b), lab) for a, b, lab in rows] == L.sample_rows()


@pytest.mark.parametrize('i', range(33))
def test_default_path_byte_identical(i):
    t, u, lab = _sample(i)
    ref = _ref()[i]
    assert ref['label'] == lab
    r0 = D.desc_g0(t, u, D.Bounds())
    assert L.uses_arg_lift(r0.cert)                              # the row exercises the default lift_arg
    assert (r0.label(), r0.cert.to_json()) == (ref['desc_g0']['verdict'], ref['desc_g0']['cert'])
    r1 = G.desc_gf(t, u, B1)
    assert (r1.label(), r1.cert.to_json()) == (ref['desc_gf']['verdict'], ref['desc_gf']['cert'])
    r2 = F.desc_gf_fast_dovetail(t, u, 1)
    assert (r2.label(), r2.cert.to_json()) == (ref['fast']['verdict'], ref['fast']['cert'])


@pytest.mark.parametrize('i', [0, 9, 16, 31])
def test_default_desc_gf_branch_of_the_fast_lane_byte_identical(i, monkeypatch):
    # every reference row is decided by the fast pass, so force it undecided: desc_gf_fast(lift='g0') must then be
    # exactly the reference desc_gf(bounds_for(1)) certificate (the lift='g0' -> stage450_gf.desc_gf branch)
    t, u, _ = _sample(i)
    ref = _ref()[i]
    monkeypatch.setattr(F, 'fast_pass', lambda *a: G.GFResult('undecided', ('fast_K',), None, {'tries': []}))
    r = F.desc_gf_fast(t, u, 1)
    assert r.stats['phase'] != 'GF-fast'
    assert (r.label(), r.cert.to_json()) == (ref['desc_gf']['verdict'], ref['desc_gf']['cert'])


@pytest.mark.parametrize('i', range(0, 33, 4))
def test_gf_lift_variants_agree_with_the_default_where_it_decides(i):
    # the new descent only adds phases AFTER desc_gf / desc_g0 failed, so a decided default is returned unchanged
    t, u, _ = _sample(i)
    ref = _ref()[i]
    assert F.desc_g0_lift(t, u, D.Bounds()).cert.to_json() == ref['desc_g0']['cert']
    assert F.desc_gf_lift(t, u, B1).cert.to_json() == ref['desc_gf']['cert']
    assert F.desc_gf_fast_dovetail(t, u, 1, lift='gf').cert.to_json() == ref['fast']['cert']


def test_unknown_lift_option_rejected():
    t, u, _ = _sample(0)
    with pytest.raises(ValueError):
        F.desc_gf_fast(t, u, 1, lift='G0')


# --- the GF function part ---------------------------------------------------------------------------------------------
def test_g0_function_part_of_an_f_engine_admits_s_x_y_but_gf_0_3_does_not():
    E = P.parse(F00S)
    C, sv, qE, qF = P._g_complete(E, E, 0, P.Budget(tmax=float('inf')))
    assert F.admits_sxy(C, sv, (qE, qF))                         # Q19's H1 hole: G0 is too coarse
    for K in (1, 2):
        C, sv, qE, qF = G.gf_complete(E, E, 0, K, (), G.Bounds())
        assert F.admits_sxy(C, sv, (qE, qF))
    C, sv, qE, qF = G.gf_complete(E, E, 0, 3, (), G.Bounds())
    assert not F.admits_sxy(C, sv, (qE, qF))


def test_lift_arg_gf_is_checked_where_the_default_is_rejected():
    E = P.parse(F00S)
    t, u = (E, P.S), (E, (P.S, P.S))                           # F 0 0 S S vs F 0 0 S (S S)
    c = P.shape_cert(0, 1, (), ())                              # S vs S S: hnfs of arity 0 and 1
    assert not P.check(D.lift_arg(c, E, E, (), ()), t, u)
    lifted = F.lift_arg_gf(c, E, E, (), (), 0, 3)
    assert lifted.level == 'shape^argGF0.3'
    assert P.check(lifted, t, u)
    assert not P.check(lifted, u, t)


# --- the Q19 round-2 rows: decided by the descent at round 1 ----------------------------------------------------------
def test_q19_rows_are_the_29():
    idx = L.q19_rows()
    assert len(idx) == len(set(idx)) == 29
    labs = [_regress(i)[2] for i in idx]
    assert sum(x.startswith('N-peel:F0') for x in labs) == 23


Q19_SAMPLE = [282, 139, 157, 272, 273, 428]                      # N-peel, E-Fpeel, -dup, G-nest2, G-nest3, F02·SS


@pytest.mark.parametrize('i', Q19_SAMPLE)
def test_q19_row_separates_by_the_descent_at_round_1(i):
    t, u, lab = _regress(i)
    assert i in L.q19_rows()
    r = F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1))
    assert r.verdict == 'separated', lab
    assert r.stats['phase'] in ('G0L', 'GFL'), lab
    assert '^argGF0.' in r.stats['root_level'], lab
    assert r.cert.path and any('fn' in e for e in r.cert.path), lab
    js = r.cert.to_json()
    assert json.loads(js)['format'] == F.LIFT_FORMAT
    assert F.recheck(js, t, u), lab
    assert not D.recheck(js, t, u)                               # a different format: the Stage 449 checker refuses it


def test_q19_row_282_is_not_decided_by_desc_gf_round_1():
    t, u, _ = _regress(282)
    r = G.desc_gf(t, u, B1)
    assert r.verdict == 'undecided' and r.stats['lift_rejected']


def test_fast_dovetail_with_gf_lift_still_tries_the_fast_pass_first():
    t, u, _ = _regress(282)
    r = F.desc_gf_fast_dovetail(t, u, 1, lift='gf')
    assert r.verdict == 'separated' and r.stats['phase'] == 'GF-fast'


# --- corrupted certificates are rejected ------------------------------------------------------------------------------
@pytest.fixture(scope='module')
def lifted282():
    t, u, _ = _regress(282)
    return t, u, F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1))


def _layer_with_fn(o):
    return next(e for e in o['path'] if 'fn' in e)


def test_corrupted_lift_certificates_rejected(lifted282):
    t, u, r = lifted282
    js = r.cert.to_json()
    assert F.recheck(js, t, u)
    obj = json.loads(js)
    bad = []
    o = json.loads(js); _layer_with_fn(o)['fn'] = [0, 2]; bad.append(o)          # a rung that admits S x y
    o = json.loads(js); del _layer_with_fn(o)['fn']; bad.append(o)               # the default G0 function part
    o = json.loads(js); _layer_with_fn(o)['fn'] = 'x'; bad.append(o)
    o = json.loads(js); _layer_with_fn(o)['fn'] = [0, -1]; bad.append(o)
    o = json.loads(js); o['leaf']['q2'] = o['leaf']['q1']; bad.append(o)
    o = json.loads(js); o['leaf']['trans'] = o['leaf']['trans'][1:]; bad.append(o)
    o = json.loads(js); o['t'], o['u'] = o['u'], o['t']; bad.append(o)
    o = json.loads(js); o['format'] = D.FORMAT; bad.append(o)
    for o in bad:
        assert not F.recheck(json.dumps(o), t, u), o.get('path')
    assert not F.recheck(js, u, t)
    assert obj['format'] == F.LIFT_FORMAT


def test_recheck_refuses_a_rung_beyond_fn_max(lifted282):
    t, u, r = lifted282
    o = json.loads(r.cert.to_json())
    _layer_with_fn(o)['fn'] = [0, F.FN_MAX + 1]
    assert not F.recheck(json.dumps(o), t, u)


def test_recheck_rebuilds_under_finite_caps(lifted282, monkeypatch):
    t, u, r = lifted282
    js = r.cert.to_json()
    assert F.recheck(js, t, u)
    monkeypatch.setattr(F, 'RECHECK_BOUNDS', G.Bounds(gf_max_states=5, gf_max_trans=5, gf_max_configs=5))
    assert not F.recheck(js, t, u)                               # the rebuild hits the cap -> False, no exception


def test_lift_limits_enforced():
    t, u, _ = _regress(282)
    with pytest.raises(ValueError):
        F.desc_gf_lift(t, u, B1, fn_K=F.FN_MAX + 1)
    with pytest.raises(ValueError):
        F.desc_gf_lift(t, u, G.bounds_for(F.LIFT_MAX_ROUND + 1), fn_K=6)
    with pytest.raises(ValueError):                              # refused up front, before the fast pass
        F.desc_gf_fast(t, u, F.LIFT_MAX_ROUND + 1, lift='gf')


def test_recheck_delegates_the_stage449_format():
    t, u, _ = _sample(0)
    ref = _ref()[0]
    assert F.recheck(ref['desc_g0']['cert'], t, u)
    assert not F.recheck(ref['desc_g0']['cert'], u, t)


def test_lift_descent_never_separates_when_the_checker_rejects(monkeypatch):
    t, u, _ = _regress(282)
    monkeypatch.setattr(P, 'check', lambda *a: False)
    assert F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1)).verdict != 'separated'


def test_lift_descent_fails_fast_when_the_root_rebuild_disagrees(monkeypatch):
    t, u, _ = _regress(282)
    real = F.LiftCert.root
    monkeypatch.setattr(F.LiftCert, 'root', lambda self: real(self)._replace(q2=real(self).q1))
    with pytest.raises(AssertionError):
        F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1))


# --- convertible controls never separate ------------------------------------------------------------------------------
def _controls():
    recs = J.load(os.path.join(HERE, 'prototypes', 'stage451', 'join_controls.jsonl.gz'))
    rows = {s: P.read_set(s) for s in ('ctrl', 'joinedctrl')}
    return {(r['set'], r['i']): rows[r['set']][r['i']] for r in recs if r['set'] in rows and r['joined']}


CTRL_SAMPLE = [('joinedctrl', 0), ('joinedctrl', 80), ('joinedctrl', 149), ('ctrl', 0), ('ctrl', 2), ('ctrl', 9)]


@pytest.mark.parametrize('s, i', CTRL_SAMPLE)
def test_controls_never_separate(s, i):
    a, b, lab = _controls()[(s, i)]
    t, u = P.parse(a), P.parse(b)
    assert F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1)).verdict != 'separated', lab
    assert F.desc_gf_fast_dovetail(t, u, 1, lift='gf').verdict != 'separated', lab


ENGINE_CTRLS = [('S S (S S) S S', 'S S (S S S) S'), ('S S (S S S) S', 'S S (S S S S)'),
                ('S (S (S S) S S)', 'S (S (S S) (S (S S)))')]      # a term vs a reduct; two reducts of one term


@pytest.mark.parametrize('x, y', ENGINE_CTRLS)
def test_engine_headed_controls_never_separate(x, y):
    # F 0 0 S x vs F 0 0 S y with x ~ y: the argument split is exactly where the GF lift applies
    E = P.parse(F00S)
    t, u = (E, P.parse(x)), (E, P.parse(y))
    r = F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1))
    assert r.verdict != 'separated'
    if r.verdict == 'convertible':
        assert F.recheck(r.cert.to_json(), t, u)


# --- determinism and CLI ----------------------------------------------------------------------------------------------
def test_determinism(lifted282):
    t, u, r = lifted282
    assert F.desc_gf_lift(t, u, B1, fn_K=F.fast_K(1)).cert.to_json() == r.cert.to_json()


def test_cli_run_with_gf_lift(tmp_path):
    out = str(tmp_path / 'f.jsonl')
    F.main(['run', REGRESS, out, '1', '--start', '282', '--count', '1', '--lift', 'gf'])
    (rec,) = [json.loads(x) for x in open(out)]
    assert rec['verdict'] == 'separated' and rec['checked'] is True and rec['phase'] == 'GF-fast'
    assert rec['lift'] == 'gf'


def test_lift_driver_q19(tmp_path):
    out = str(tmp_path / 'q.jsonl')
    L.main(['rows', REGRESS, out, '282'])
    (rec,) = [json.loads(x) for x in open(out)]
    assert rec['verdict'] == 'separated' and rec['checked'] is True and rec['phase'] == 'G0L'
    assert '^argGF0.3' in rec['root_level']


# --- the committed certificates (prototypes/stage452/lift_q19_certs.jsonl.gz) -----------------------------------------
CERTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prototypes', 'stage452', 'lift_q19_certs.jsonl.gz')


def _cert_recs():
    with gzip.open(CERTS, 'rt') as f:
        return [json.loads(x) for x in f if x.strip()]


def test_committed_certs_are_the_29_q19_rows_and_all_recheck():
    recs = _cert_recs()
    assert [r['i'] for r in recs] == L.q19_rows()
    assert all(r['cert']['format'] == 'stage452-desc-lift/1' for r in recs)
    assert L.recheck_certs(CERTS) == (29, 29)


def test_committed_cert_rejected_when_corrupted_or_rebound():
    recs = _cert_recs()
    r0, r1 = recs[0], recs[1]
    t, u = P.parse(r0['t']), P.parse(r0['u'])
    bad = json.loads(json.dumps(r0['cert']))
    bad['path'][0]['fn'] = [0, 2]
    assert not F.recheck(json.dumps(bad), t, u)
    assert not F.recheck(json.dumps(r0['cert']), u, t)
    assert not F.recheck(json.dumps(r0['cert']), P.parse(r1['t']), P.parse(r1['u']))


def test_cli_certs_regenerates_one_row_identically(tmp_path, monkeypatch):
    monkeypatch.setattr(L, 'q19_rows', lambda: [282])
    out = str(tmp_path / 'c.jsonl.gz')
    L.main(['certs', out])
    with gzip.open(out, 'rt') as f:
        (rec,) = [json.loads(x) for x in f]
    (ref,) = [r for r in _cert_recs() if r['i'] == 282]
    assert rec == ref
