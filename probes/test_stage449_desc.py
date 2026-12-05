# Stage 449 tests: DESC-G0, the deterministic descent + G0 separator (bound-explicit verdicts, persisted certificates
# re-checked by stage447_sep's independent checker).
import json
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage449_desc as D

HERE = os.path.dirname(os.path.abspath(__file__))
TW1 = 'S (S (S S) S) (S S S)'
TW2 = 'S (S S (S S S)) (S (S S S) S)'
CAND = ('S S S (S (S (S (' + TW1 + ')))) (S (S S))', 'S S S (S (S (S (' + TW2 + ')))) (S (S S))')
CONTROLS = [
    ('(' + TW1 + ') S', '(' + TW2 + ') S'),                     # twin_app_joinable
    ('S S (S S) S S', 'S S (S S S) S'),                         # a term vs a reduct
    ('S S (S S S) S', 'S S (S S S S)'),                         # two reducts of one term
    ('S (S (S S) S S)', 'S (S (S S) (S (S S)))'),               # a term vs a reduct, under S
]


def _cand():
    return P.parse(CAND[0]), P.parse(CAND[1])


@pytest.fixture(scope='module')
def cand_result():
    t, u = _cand()
    return D.desc_g0(t, u, D.Bounds())


@pytest.fixture(scope='module')
def fjb_result():
    return D.desc_g0(P.fjb(1, 4), P.fjb(0, 4), D.Bounds())


def test_candidate1_separates(cand_result):
    t, u = _cand()
    r = cand_result
    assert r.verdict == 'separated' and r.label() == 'separated'
    assert P.check(r.cert.root(), t, u)
    assert r.stats['leaf_kind'] in D.LEAF_KINDS


def test_fjb_1_4_vs_0_4_separates(fjb_result):
    r = fjb_result
    assert r.verdict == 'separated'
    assert P.check(r.cert.root(), P.fjb(1, 4), P.fjb(0, 4))
    assert r.stats['leaf_depth'] >= 1                           # found below the root, through hnf layers
    assert any(e['op'] == 'hnf' for e in r.cert.path)


@pytest.mark.parametrize('a, b', CONTROLS)
def test_controls_never_separated(a, b):
    t, u = P.parse(a), P.parse(b)
    assert P.joinsearch(t, u) is True                           # convertible
    r = D.desc_g0(t, u, D.Bounds(max_depth=4))
    assert r.verdict != 'separated' and (r.cert is None or r.cert.verdict != 'separated')


def test_control_convertible_witness():
    # S S (S S S) S and S S (S S S S) are two reducts of one term: same hnf after head steps -> a replayable witness
    t, u = P.parse(CONTROLS[2][0]), P.parse(CONTROLS[2][1])
    r = D.desc_g0(t, u, D.Bounds(max_depth=4))
    assert r.verdict == 'convertible'
    js = r.cert.to_json()
    assert D.recheck(js, t, u)
    assert P.replay(t, r.cert.witness[0]) == P.replay(u, r.cert.witness[1])


def test_shape_leaf():
    # S (S S) (hnf arity 1) vs S S S (S S) (hnf S (S S) (S (S S)), arity 2): leaf L1 at the root
    t, u = P.parse('S (S S)'), P.parse('S S S (S S)')
    r = D.desc_g0(t, u, D.Bounds())
    assert r.verdict == 'separated' and r.stats['leaf_kind'] == 'L1' and r.stats['leaf_depth'] == 0
    assert D.recheck(r.cert.to_json(), t, u)


def test_depth_bound_is_reported_not_unseparable():
    # F(1,4) vs F(0,4) needs a descent below depth 1: with max_depth = 1 the verdict is undecided(max_depth)
    r = D.desc_g0(P.fjb(1, 4), P.fjb(0, 4), D.Bounds(max_depth=1))
    assert r.verdict == 'undecided' and 'max_depth' in r.bounds_hit and r.cert is None
    assert r.label().startswith('undecided(') and 'max_depth' in r.label()


def test_recheck_round_trip(cand_result, fjb_result, tmp_path):
    t, u = _cand()
    js = cand_result.cert.to_json()
    assert D.recheck(js, t, u)
    assert D.Cert.from_json(js).to_json() == js
    js2 = fjb_result.cert.to_json()
    assert D.recheck(js2, P.fjb(1, 4), P.fjb(0, 4))
    assert not D.recheck(js2, t, u)                             # a certificate for another pair
    p = tmp_path / 'certs.jsonl'
    p.write_text(json.dumps({'cert': json.loads(js)}) + '\n' + json.dumps({'cert': json.loads(js2)}) + '\n')
    assert D.recheck_file(str(p)) == (2, 0)


def test_corrupted_certificate_rejected(fjb_result):
    t, u = P.fjb(1, 4), P.fjb(0, 4)
    obj = json.loads(fjb_result.cert.to_json())
    leaf = obj['leaf']
    bad = []
    b2 = json.loads(json.dumps(obj))                            # q2 := q1
    b2['leaf']['q2'] = leaf['q1']
    bad.append(b2)
    b3 = json.loads(json.dumps(obj))                            # a descent step not at a redex
    b3['path'][0]['steps_t'] = ['R'] + b3['path'][0]['steps_t']
    bad.append(b3)
    b4 = json.loads(json.dumps(obj))                            # the wrong component
    b4['path'][-1]['comp'] = 1 - b4['path'][-1]['comp'] if b4['path'][-1]['op'] == 'hnf' else 5
    bad.append(b4)
    b5 = json.loads(json.dumps(obj))                            # garbage
    b5['leaf']['trans'] = 'x'
    bad.append(b5)
    for b in bad:
        assert not D.recheck(json.dumps(b), t, u)
    # the accepted pair forced into reach: only meaningful for a leaf at the root (a lift recomputes reach)
    t1, u1 = P.parse('S (S S)'), P.parse('S S S (S S)')
    root = json.loads(D.desc_g0(t1, u1, D.Bounds()).cert.to_json())
    assert root['path'] == []
    root['leaf']['reach'].append([root['leaf']['q1'], root['leaf']['q2']])
    assert not D.recheck(json.dumps(root), t1, u1)
    # dropping transitions: at least one deletion breaks the certificate
    rejected = 0
    for i in range(len(leaf['trans'])):
        b = json.loads(json.dumps(obj))
        del b['leaf']['trans'][i]
        if not D.recheck(json.dumps(b), t, u):
            rejected += 1
    assert rejected >= 1


def test_determinism_byte_identical(cand_result, fjb_result):
    t, u = _cand()
    assert D.desc_g0(t, u, D.Bounds()).cert.to_json() == cand_result.cert.to_json()
    assert D.desc_g0(P.fjb(1, 4), P.fjb(0, 4), D.Bounds()).cert.to_json() == fjb_result.cert.to_json()


def test_determinism_across_hash_seeds(cand_result):
    code = ('import stage447_sep as P, stage449_desc as D; t, u = P.parse(%r), P.parse(%r); '
            'print(D.desc_g0(t, u, D.Bounds()).cert.to_json())' % CAND)
    out = subprocess.run([sys.executable, '-c', code], cwd=HERE, capture_output=True, text=True, check=True,
                         env=dict(os.environ, PYTHONHASHSEED='12345')).stdout.strip()
    assert out == cand_result.cert.to_json()


def test_cli_run_and_recheck(tmp_path):
    inp = tmp_path / 'pairs.txt'
    inp.write_text('# test\n%s | %s | cand1\nS (S S) | S S S (S S) | shape\n%s | %s | ctrl\n'
                   % (CAND[0], CAND[1], CONTROLS[2][0], CONTROLS[2][1]))
    out = tmp_path / 'out.jsonl'
    D.main(['run', str(inp), '0', '3', str(out), '--max-depth', '4'])
    recs = [json.loads(x) for x in out.read_text().splitlines()]
    assert [r['verdict'] for r in recs] == ['separated', 'separated', 'convertible']
    assert all(r['checked'] for r in recs)
    assert D.recheck_file(str(out)) == (3, 0)


# --- fix round 1: argument descent at head-divergent splits; the dovetailed procedure; recheck bound to set rows ----
ENGINE = CAND[0]                                                # head-divergent (no hnf within 3,000 head steps)


def test_argument_descent_at_divergent_split():
    # E F(1,4) vs E F(0,4), E a head-divergent engine: G0 at the root fails, the pair differs only in the last
    # argument, and the separation of the arguments is lifted through the application (comp 1)
    E = P.parse(ENGINE)
    assert P.head_normalise(E, 3000, 5000)[0] is None
    t, u = (E, P.fjb(1, 4)), (E, P.fjb(0, 4))
    assert P.separate(t, u, P.Budget(tmax=float('inf')), g_levels=(0,), v_levels=()) is None
    r = D.desc_g0(t, u, D.Bounds())
    assert r.verdict == 'separated'
    assert r.cert.path[0]['op'] == 'app' and r.cert.path[0]['comp'] == 1
    assert D.recheck(r.cert.to_json(), t, u)
    assert P.check(r.cert.root(), t, u)


def test_function_descent_at_divergent_split():
    # (E F(1,4)) x vs (E F(0,4)) x: the function parts differ under a common argument -> comp 0 (lift_app), then the
    # argument split inside it -> comp 1 (lift_arg)
    E, x = P.parse(ENGINE), P.parse('S S')
    t, u = ((E, P.fjb(1, 4)), x), ((E, P.fjb(0, 4)), x)
    r = D.desc_g0(t, u, D.Bounds())
    assert r.verdict == 'separated'
    assert [(e['op'], e['comp']) for e in r.cert.path[:2]] == [('app', 0), ('app', 1)]
    assert D.recheck(r.cert.to_json(), t, u)


def test_lift_app_checked():
    t, u = _cand()
    c = P.separate(t, u, P.Budget(tmax=float('inf')), g_levels=(0,), v_levels=())
    lifted = D.lift_app(c, (), ())
    assert P.check(lifted, (t, P.S), (u, P.S))


def test_bounds_for_monotone():
    prev = None
    for B in range(1, 8):
        bd = D.bounds_for(B)
        if prev is not None:
            assert all(x > y for x, y in zip(bd, prev))
        prev = bd
    assert D.bounds_for(1).split_max >= 64


def test_dovetail_candidate1():
    t, u = _cand()
    r = D.desc_g0_dovetail(t, u, max_round=2)
    assert r.verdict == 'separated' and r.stats['round'] == 1
    assert D.recheck(r.cert.to_json(), t, u)


def test_dovetail_control():
    t, u = P.parse(CONTROLS[2][0]), P.parse(CONTROLS[2][1])
    r = D.desc_g0_dovetail(t, u, max_round=2)
    assert r.verdict == 'convertible'
    assert P.replay(t, r.cert.witness[0]) == P.replay(u, r.cert.witness[1])


def test_dovetail_round_cap_is_undecided():
    r = D.desc_g0_dovetail(P.fjb(1, 4), P.fjb(0, 4), max_round=0)
    assert r.verdict == 'undecided' and 'max_round' in r.bounds_hit


def test_recheck_catches_recursion_error(cand_result, monkeypatch):
    t, u = _cand()
    js = cand_result.cert.to_json()

    def boom(*a):
        raise RecursionError()
    monkeypatch.setattr(P, 'check', boom)
    assert D.recheck(js, t, u) is False


def test_recheck_file_binds_set_row(tmp_path):
    inp = tmp_path / 'pairs.txt'
    inp.write_text('%s | %s | cand1\nS (S S) | S S S (S S) | shape\n' % CAND)
    out = tmp_path / 'out.jsonl'
    D.main(['run', str(inp), '0', '2', str(out), '--max-depth', '4'])
    assert D.recheck_file(str(out)) == (2, 0)
    recs = [json.loads(x) for x in out.read_text().splitlines()]
    recs[0]['i'], recs[1]['i'] = 1, 0                            # each certificate is valid, but for the other row
    out.write_text(''.join(json.dumps(r) + '\n' for r in recs))
    assert D.recheck_file(str(out)) == (2, 2)
