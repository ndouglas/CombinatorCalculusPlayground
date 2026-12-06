# Stage 453, Task 2 tests: the period rung (stage453_period). The tower-collapsing abstraction TAbs(K, thr, per)
# crossed with GF's origin naming; every 'separated' verdict carries a stage447_sep.Cert that stage447_sep.check
# accepted on the exact pair (docs/superpowers/specs/2026-12-06-period-rung-design.md, Goal 2).
import json
import os

import pytest

import stage447_sep as P
import stage451_join as J
import stage452_kcensus as KC
import stage453_period as R

HERE = os.path.dirname(os.path.abspath(__file__))
RESIDUE = os.path.join(HERE, 'prototypes', 'stage450', 'undecided_open.txt')
CONTROLS = (0, 1, 2, 3, 5)          # 0-based Stage 450 residue rows (11 / 12 leaves; Stage 451: all convertible)
CONTROL_RUNGS = [(4, 2), (4, 3), (6, 5)]   # the default control matrix; STAGE453_FULL=1 adds every PERIOD_LADDER rung
FULL = os.environ.get('STAGE453_FULL') == '1'
Y06_ROW = 120                       # stage452_kcensus.rows() index of y06 n = 0, p = 1


def _engine(y, sa, sb):
    """the engine row of y whose states are sa ~ sb (from the Stage 452 row sets)"""
    for s, i, a, b, lab in KC.rows():
        yy, n, p, xa, xb = KC.parse_label(lab)
        if yy == y and xa == list(sa) and xb == list(sb):
            return P.parse(a), P.parse(b)
    raise KeyError((y, sa, sb))


@pytest.fixture(scope='module')
def y06_11_01():
    return _engine('y06', (1, 1), (0, 1))


@pytest.fixture(scope='module')
def y06_33_13():
    return _engine('y06', (3, 3), (1, 3))


@pytest.fixture(scope='module')
def sep42(y06_11_01):
    t, u = y06_11_01
    return R.period_separate(t, u, 4, 2)


# --- the abstraction --------------------------------------------------------------------------------------------------
def test_tabs_height_classes():
    ab = R.TAbs(4, 1, 2)
    assert [ab.cls(h) for h in range(6)] == [0, 1, 2, 1, 2, 1]


def test_tabs_tower_node_counts_one_level():
    ab = R.TAbs(2, 1, 3)
    v = ab.app(('S', 'S'), ab.app(('S', 'S'), 'S'))
    assert v == ('T', 2, 'S')


def test_ladder_is_the_stated_set_cheapest_first():
    assert R.PERIOD_LADDER == [(K, m) for K in (4, 5, 6) for m in (2, 3, 4, 5)]


# --- y06 (R20 §2) -----------------------------------------------------------------------------------------------------
def test_y06_11_01_separated_at_K4_m2(sep42):
    assert sep42[0] == 'separated'


def test_y06_11_01_certificate_checks(sep42, y06_11_01):
    t, u = y06_11_01
    assert P.check(sep42[1]['cert'], t, u) is True


def test_y06_33_13_not_separated_at_K4_m2(y06_33_13):
    t, u = y06_33_13
    assert R.period_separate(t, u, 4, 2)[0] in ('merged', 'same')


def test_y06_33_13_separated_at_K4_m3(y06_33_13):
    t, u = y06_33_13
    v, info = R.period_separate(t, u, 4, 3)
    assert v == 'separated' and P.check(info['cert'], t, u)


# --- certificates are never trusted unchecked -------------------------------------------------------------------------
def test_tampered_certificate_is_rejected(sep42, y06_11_01):
    t, u = y06_11_01
    assert P.check(R.tamper(sep42[1]['cert']), t, u) is False


def test_tamper_edits_one_transition_into_an_existing_state(sep42):
    c = sep42[1]['cert']
    d = R.tamper(c)
    states = {x for tr in c.trans for x in tr}
    diff = set(c.trans) ^ set(d.trans)
    assert len(diff) == 2 and {x for tr in diff for x in tr} <= states


@pytest.fixture
def tampering(monkeypatch):
    """every certificate the completion builds comes out tampered"""
    real = P.Cert

    def bad(*a, **k):
        return R.tamper(real(*a, **k))
    monkeypatch.setattr(R.P, 'Cert', bad)


def test_tampered_period_separate_is_rejected(tampering, y06_11_01):
    t, u = y06_11_01
    v, info = R.period_separate(t, u, 4, 2)
    assert (v, 'cert' in info) == ('rejected', False)


def test_tampered_period_fast_is_rejected(tampering, y06_11_01):
    t, u = y06_11_01
    assert R.period_fast(t, u, ladder=[(4, 2)])['verdict'] == 'rejected'


def test_separated_only_after_check(monkeypatch, y06_11_01):
    t, u = y06_11_01
    calls = []
    monkeypatch.setattr(R.P, 'check', lambda c, a, b: calls.append((a, b)) or False)
    v, info = R.period_separate(t, u, 4, 2)
    assert (v, calls, 'cert' in info) == ('rejected', [(t, u)], False)


def test_fast_never_separated_without_check(monkeypatch, y06_11_01):
    t, u = y06_11_01
    monkeypatch.setattr(R.P, 'check', lambda c, a, b: False)
    assert R.period_fast(t, u, ladder=[(4, 2)])['verdict'] == 'rejected'


# --- convertible controls (Stage 450 residue, joined by Stage 451) ----------------------------------------------------
@pytest.fixture(scope='module')
def controls():
    rows = P.read_set(RESIDUE)
    return {i: (P.parse(rows[i][0]), P.parse(rows[i][1])) for i in CONTROLS}


@pytest.mark.parametrize('row', CONTROLS)
def test_control_is_convertible(controls, row):
    assert J.join(*controls[row]) is not None


# one test per (row, rung) keeps each under 60 s (K = 6 rungs take ~13 s each)
@pytest.mark.parametrize('rung', CONTROL_RUNGS, ids=lambda r: 'K%d-m%d' % r)
@pytest.mark.parametrize('row', CONTROLS)
def test_convertible_control_never_separated(controls, row, rung):
    assert R.period_fast(*controls[row], ladder=[rung])['verdict'] == 'merged'


# the full sweep: with the tests above, period_fast over the whole PERIOD_LADDER (~4 min)
@pytest.mark.skipif(not FULL, reason='full 12-rung control sweep: set STAGE453_FULL=1')
@pytest.mark.parametrize('rung', [r for r in R.PERIOD_LADDER if r not in CONTROL_RUNGS], ids=lambda r: 'K%d-m%d' % r)
@pytest.mark.parametrize('row', CONTROLS)
def test_convertible_control_never_separated_full(controls, row, rung):
    assert R.period_fast(*controls[row], ladder=[rung])['verdict'] == 'merged'


# --- period_fast and determinism --------------------------------------------------------------------------------------
def test_fast_y06_33_13_first_rung(y06_33_13):
    t, u = y06_33_13
    r = R.period_fast(t, u)
    assert (r['verdict'], r['K'], r['m']) == ('separated', 4, 3)


def test_fast_certificate_checks(y06_33_13):
    t, u = y06_33_13
    assert P.check(R.period_fast(t, u)['cert'], t, u) is True


def test_deterministic(y06_11_01):
    t, u = y06_11_01
    a, b = R.period_separate(t, u, 4, 2), R.period_separate(t, u, 4, 2)
    assert (a[0], a[1]['states'], a[1]['cert']) == (b[0], b[1]['states'], b[1]['cert'])


def test_cap_is_not_a_verdict(y06_11_01):
    t, u = y06_11_01
    v, info = R.period_separate(t, u, 4, 2, caps=R.Caps(maxst=50, maxtr=10**6, maxcf=10**7))
    assert v == 'cap' and 'cert' not in info


# --- CLI --------------------------------------------------------------------------------------------------------------
def test_run_writes_a_record(tmp_path):
    out = tmp_path / 'r.jsonl'
    R.run('engine', str(out), Y06_ROW, 1)          # y06 n = 0, p = 1
    rec = json.loads(out.read_text())
    assert (rec['y'], rec['a'], rec['b'], rec['verdict'], rec['K'], rec['m'], rec['checked']) == (
        'y06', [1, 1], [0, 1], 'separated', 4, 2, True)
