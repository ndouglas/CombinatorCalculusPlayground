# Stage 461, Task 1 tests: the stream-phase rung (stage461_phase; docs/rta97-r27-recon-2026-12-07.md, notes §53).
#
# PhiAbs = stage453_period.TAbs + an atom 'c' + stream-phase atoms ('Z', phi): the engine F(J, b, y) has
# phi = -q n(J-1, b) mod M and ('Z', phi) x = ('Z', phi + 1). These tests hold the port to R27's measured results:
#
# * round_index against the saw2 successor (stage452_sets.st_next = Sawtooth2.saw2Next); phase_of_engine against the
#   evaluator on bare engines; the phase is constant along the head stream (evaluator, not the formula);
# * per pair: y00 / y06 `1.1~0.1` separated, the certificate accepted by check AND check_ref, rejected swapped and
#   tampered; the phase-off control and the convertible controls are not separated; a rejected certificate raises;
# * uniform (one pair-independent automaton per y): y06 M = 4 separates all 33 rows; y00 M = 2 separates exactly the
#   odd-p rows (batched over one module-scoped build); y00 M = 4 separates even-p rows too.
# STAGE461_FULL=1 adds the single-call uniform_rows runs for y00 (M = 2 and M = 4, about 60-110 s each).
import json
import os

import pytest

import stage447_sep as P
import stage452_kcensus as KC
import stage452_sets as T
import stage453_period as PP
import stage461_phase as Z

FULL = os.environ.get('STAGE461_FULL') == '1'


def _rows(yname):
    return [(n, p, t, u) for n, p, lab, t, u in Z.y_rows(yname)]


@pytest.fixture(scope='module')
def y00():
    return Z.kernel_y('y00')


@pytest.fixture(scope='module')
def y06():
    return Z.kernel_y('y06')


@pytest.fixture(scope='module')
def y00_sep(y00):
    t, u = Z.engine_row('y00', '1.1~0.1')
    return t, u, Z.phase_separate(t, u, y00.term, y00.q, K=4, M=2)


def _evaluator(ab):
    memo = {}

    def av(x):
        if x == P.S:
            return ab.leaf()
        r = memo.get(x)
        if r is None:
            r = memo[x] = ab.app(av(x[0]), av(x[1]))
        return r
    return av


# --- the round index and the phase ------------------------------------------------------------------------------------
def test_round_index_origin_is_zero():
    assert Z.round_index(1, 1) == 0


def test_round_index_advances_by_one_per_saw2_step():
    s = (1, 1)
    for n in range(80):
        assert Z.round_index(*s) == n
        s = T.st_next(s)


def test_round_index_of_saw2St():
    assert [Z.round_index(*T.st((1, 1), n)) for n in range(15)] == list(range(15))


@pytest.mark.parametrize('yname', ['y00', 'y06'])
@pytest.mark.parametrize('M', [2, 3, 4])
def test_phase_of_engine_matches_evaluator(yname, M):
    k = Z.kernel_y(yname)
    ab = Z.PhiAbs(4, 1, 2 * M, Z.yset(k.term, 4, 2 * M), 'n', M, k.q)
    av = _evaluator(ab)
    for J in range(2 * M + 2):
        for b in range(4 * M + 2):
            assert av(P.fjb(J, b, k.term)) == ('Z', Z.phase_of_engine(J, b, k.q, M)), (J, b)


def test_phase_off_maps_every_engine_to_zero(y00):
    ab = Z.PhiAbs(4, 1, 4, Z.yset(y00.term, 4), 'none', 2, y00.q)
    av = _evaluator(ab)
    assert {av(P.fjb(J, b, y00.term)) for J in range(6) for b in range(10)} == {('Z', 0)}


def test_phiabs_needs_thr1_and_per_multiple_of_2M(y00):
    ys = Z.yset(y00.term, 4)
    with pytest.raises(ValueError):
        Z.PhiAbs(4, 1, 6, ys, 'n', 4, 3)
    with pytest.raises(ValueError):
        Z.PhiAbs(4, 2, 4, ys, 'n', 2, 3)
    with pytest.raises(ValueError):
        Z.PhiAbs(4, 1, 4, ys, 'bogus', 2, 3)


def test_c_atom_and_z_application():
    ab = Z.PhiAbs(4, 1, 4, set(), 'n', 2, 3)
    assert ab.app(('S', ('S', 'S')), ('S', 'S')) == 'c'
    assert ab.app(('Z', 1), 'S') == ('Z', 0)
    assert ab.cut(('Z', 1), 1) == ('Z', 1)


@pytest.mark.parametrize('yname', ['y00', 'y06'])
def test_phase_constant_along_head_stream(yname):
    """the evaluator's value of every engine-headed head reduct of t equals t's ('Z', phi), M = 2, 3, 4"""
    k = Z.kernel_y(yname)
    t0, _ = Z.engine_row(yname, '1.1~0.1')
    for M in (2, 3, 4):
        av = _evaluator(Z.PhiAbs(4, 1, 2 * M, Z.yset(k.term, 4, 2 * M), 'n', M, k.q))
        v0 = av(t0)
        assert v0[0] == 'Z'
        x, steps, seen = t0, 0, []
        for _ in range(120):
            h, args = P.spine(x)
            assert len(args) >= 3                       # an engine stream never head-normalises
            x = P.step_at(x, 'L' * (len(args) - 3))
            steps += 1
            e = Z.engine_head(x, k.term)
            if e is not None:
                seen.append(e)
                assert av(x) == v0, (M, steps, e)
        assert steps >= 30
        assert len(seen) >= 10                          # the stream passes >= 10 engine heads (rounds and resets)
        states = [(J - 1, b) for (J, b, nargs) in seen]
        assert states[:4] == [(0, 1), (-1, 1), (2, 2), (1, 2)]   # F(0, 1) -> F(3, 2): the first reset


# --- per pair ---------------------------------------------------------------------------------------------------------
def test_y00_pair_separated(y00_sep):
    t, u, r = y00_sep
    assert r.verdict == 'separated'
    assert isinstance(r.cert, P.Cert)
    assert r.states > 0 and r.trans > 0 and r.reach > 0
    assert (r.v1, r.v2) == (('Z', 0), ('Z', 1))


def test_y00_cert_check_accepts(y00_sep):
    t, u, r = y00_sep
    assert P.check(r.cert, t, u) is True


def test_y00_cert_check_ref_accepts(y00_sep):
    t, u, r = y00_sep
    assert P.check_ref(r.cert, t, u) is True


def test_y00_cert_swapped_pair_rejected(y00_sep):
    t, u, r = y00_sep
    assert P.check(r.cert, u, t) is not True


def test_y00_cert_tampered_rejected(y00_sep):
    t, u, r = y00_sep
    assert P.check(PP.tamper(r.cert), t, u) is not True


def test_y00_phase_off_control_same(y00):
    t, u = Z.engine_row('y00', '1.1~0.1')
    r = Z.phase_separate(t, u, y00.term, y00.q, K=4, M=2, mode='none')
    assert r.verdict == 'same'
    assert r.cert is None


@pytest.mark.parametrize('k', [11, 23])
def test_convertible_control_not_separated(y00, k):
    t, _ = Z.engine_row('y00', '1.1~0.1')
    u = t
    for _ in range(k):
        u = P.step_at(u, P.lo_path(u))
    assert u != t
    r = Z.phase_separate(t, u, y00.term, y00.q, K=4, M=2)
    assert r.verdict in ('same', 'merged')
    assert r.cert is None


def test_y06_pair_separated_and_checked(y06):
    t, u = Z.engine_row('y06', '1.1~0.1')
    r = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2)
    assert r.verdict == 'separated'
    assert P.check(r.cert, t, u) is True
    assert P.check_ref(r.cert, t, u) is True


def test_y06_pair_bitset_closure_same_verdict(y06):
    t, u = Z.engine_row('y06', '1.1~0.1')
    a = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2)
    b = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2, closure='bitset')
    assert b.verdict == 'separated'
    assert a.cert == b.cert


def test_rejected_certificate_raises(y06, monkeypatch):
    t, u = Z.engine_row('y06', '1.1~0.1')
    monkeypatch.setattr(P, 'check', lambda cert, t, u: False)
    with pytest.raises(RuntimeError):
        Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2)


def test_cap_is_reported_not_raised(y06):
    t, u = Z.engine_row('y06', '1.1~0.1')
    r = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2, caps=PP.Caps(maxst=50))
    assert r.verdict == 'cap'
    assert r.cert is None and r.reason


def test_bad_closure_rejected(y06):
    t, u = Z.engine_row('y06', '1.1~0.1')
    with pytest.raises(ValueError):
        Z.phase_separate(t, u, y06.term, y06.q, closure='nope')


def test_engine_row_lookup_unknown_label_raises():
    with pytest.raises(KeyError):
        Z.engine_row('y00', '9.9~9.9')


# --- uniform ----------------------------------------------------------------------------------------------------------
def test_uniform_y06_m4_separates_all_33_rows():
    res = Z.uniform_rows('y06', 4, 4)
    assert len(res) == 33
    assert all(r.verdict == 'separated' and r.checked is True for r in res)


@pytest.fixture(scope='module')
def uni_y00_m2(y00):
    return Z.uniform_build(y00.term, y00.q, 4, 2)


@pytest.mark.parametrize('batch', range(3))
def test_uniform_y00_m2_separates_exactly_odd_p(uni_y00_m2, batch):
    rows = _rows('y00')
    assert len(rows) == 33
    for n, p, t, u in rows[batch::3]:                   # rows are n-major, p = 1, 2, 3: batch b holds p = b + 1
        r = Z.uniform_row(uni_y00_m2, t, u)
        if p % 2:
            assert r.verdict == 'separated' and r.checked is True, (n, p)
        else:
            assert r.verdict == 'same' and r.checked is None, (n, p)    # one Z state: phases coincide mod 2
            assert r.v1 == r.v2 and r.v1[0] == 'Z'


def test_uniform_y00_m4_separates_even_p_rows(y00):
    aut = Z.uniform_build(y00.term, y00.q, 4, 4)
    rows = [x for x in _rows('y00') if x[0] in (0, 5, 10)]
    assert {p for n, p, t, u in rows} == {1, 2, 3}
    for n, p, t, u in rows:
        r = Z.uniform_row(aut, t, u)
        assert r.verdict == 'separated' and r.checked is True, (n, p)


def test_uniform_row_outside_automaton_raises(uni_y00_m2):
    t, u = Z.engine_row('y06', '1.1~0.1')          # y06 engines are not in y00's uniform automaton
    with pytest.raises(ValueError):
        Z.uniform_row(uni_y00_m2, t, u)


@pytest.mark.skipif(not FULL, reason='single-call uniform_rows over y00 (60-110 s): set STAGE461_FULL=1')
@pytest.mark.parametrize('M', [2, 4])
def test_uniform_rows_y00_full(M):
    res = Z.uniform_rows('y00', 4, M)
    assert len(res) == 33
    sep = [(r.n, r.p) for r in res if r.verdict == 'separated' and r.checked is True]
    if M == 2:
        assert sep == [(r.n, r.p) for r in res if r.p % 2]
    else:
        assert len(sep) == 33


# --- CLI --------------------------------------------------------------------------------------------------------------
def test_cli_pair_prints_json(capsys):
    Z.main(['pair', 'y06', '1.1~0.1'])
    rec = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rec['y'] == 'y06' and rec['lab'] == '1.1~0.1' and rec['verdict'] == 'separated' and rec['checked'] is True


def test_cli_uniform_prints_json(capsys):
    Z.main(['uniform', 'y06', '4', '4'])
    lines = [json.loads(x) for x in capsys.readouterr().out.strip().splitlines()]
    rows = [x for x in lines if 'lab' in x]
    assert len(rows) == 33 and all(x['verdict'] == 'separated' and x['checked'] is True for x in rows)


def test_cli_usage_error():
    with pytest.raises(SystemExit):
        Z.main(['bogus'])


def test_phiabs_rejects_negative_period():
    with pytest.raises(ValueError):
        Z.PhiAbs(4, 1, -4, frozenset(), 'n', 2, 3)


def test_uniform_rows_marks_an_uncovered_row_without_losing_the_rest(monkeypatch):
    real = Z.uniform_row
    calls = []

    def flaky(aut, t, u, n=None, p=None, lab=None):
        calls.append(lab)
        if len(calls) == 1:
            raise ValueError('term not covered by the uniform automaton')
        return real(aut, t, u, n, p, lab)
    monkeypatch.setattr(Z, 'uniform_row', flaky)
    res = Z.uniform_rows('y06', 4, 4)
    assert res[0].verdict == 'uncovered'
    assert res[0].checked is None
    assert all(r.verdict == 'separated' for r in res[1:])
    assert len(res) == 33
