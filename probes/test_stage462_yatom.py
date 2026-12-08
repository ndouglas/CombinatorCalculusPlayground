# Stage 462, Task 1 tests: the yatom phase abstraction (stage462_yatom; docs/rta97-r28-recon-2026-12-08.md).
#
# PhiAbsY = stage461_phase.PhiAbs + exact naming of y: every non-leaf subterm of y is valued ('Y', i, v) and y itself
# is the atom 'y' (ysatom: y's first lo-reducts are atoms ('y', i) too). R28 found that at K = 4 a deep y (y13) is
# truncated, so `y E` collides with `S (S S) S E`; these tests hold the port to R28's measured results:
#
# * the regression: y13, K = 4: `y E` and `S (S S) S E` share a value under base PhiAbs and differ under yatom;
# * the algebra stays finite: nested y applications are truncated like any other value;
# * the default abstraction of stage461_phase is unchanged (same certificate with and without the base factory);
# * uniform K = 4, M = 4 under yatom: y13, y06 and yU09 separate all 33 rows, every certificate checked (Stage 461's
#   base PhiAbs merged all 33 of y13 and of yU09);
# * controls: t against its own 11-step lo-reduct per pair is not separated; the phase-off mode is not separated.
import pytest

import stage447_sep as P
import stage461_phase as Z
import stage462_yatom as Y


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


def _depth(v):
    if not isinstance(v, tuple):
        return 0
    return 1 + max(_depth(x) for x in v)


@pytest.fixture(scope='module')
def y13():
    return Z.kernel_y('y13')


def _collision_terms(y):
    """(y E, S (S S) S E) with E = F(2, 1, y), the next engine of a y13 round (R28 section 1)"""
    E = P.fjb(2, 1, y)
    s_ss_s = P.app(P.S, (P.S, P.S), P.S)
    return (y, E), (s_ss_s, E)


# --- the abstraction --------------------------------------------------------------------------------------------------
def test_base_k4_collides_y_e_with_s_ss_s_e(y13):
    a, b = _collision_terms(y13.term)
    av = _evaluator(Y.make('base', y13.term, y13.q, 4, 4))
    assert av(a) == av(b)


def test_yatom_k4_separates_y_e_from_s_ss_s_e(y13):
    a, b = _collision_terms(y13.term)
    av = _evaluator(Y.make('yatom', y13.term, y13.q, 4, 4))
    assert av(a) != av(b)


def test_yatom_names_y_and_its_subterms(y13):
    av = _evaluator(Y.make('yatom', y13.term, y13.q, 4, 4))
    assert av(y13.term) == 'y'
    assert av(y13.term[0])[0] == 'Y'                # S (S (S (S S) S)): a tagged y-subterm


def test_ysatom_names_lo_reducts():
    k = Z.kernel_y('y27')                            # y27 = S S S S S (S S) is reducible
    red = Y.lo_reducts(k.term)
    assert red
    av = _evaluator(Y.make('ysatom', k.term, k.q, 4, 5))
    assert av(k.term) == 'y' and av(red[0]) == ('y', 1)


def test_yatom_engine_rule_sees_y(y13):
    av = _evaluator(Y.make('yatom', y13.term, y13.q, 4, 4))
    for J in range(10):
        for b in range(18):
            assert av(P.fjb(J, b, y13.term)) == ('Z', Z.phase_of_engine(J, b, y13.q, 4)), (J, b)


def test_yatom_nested_y_applications_stay_bounded(y13):
    """finite algebra: y (y (... (y S))) is truncated at depth K like any other value"""
    ab = Y.make('yatom', y13.term, y13.q, 4, 4)
    av = _evaluator(ab)
    x = P.S
    for _ in range(12):
        x = (y13.term, x)
    assert _depth(av(x)) <= ab.K + 1


def test_make_unknown_variant_rejected(y13):
    with pytest.raises(ValueError):
        Y.make('bogus', y13.term, y13.q, 4, 4)


def test_factory_base_is_stage461_default():
    y06 = Z.kernel_y('y06')
    t, u = Z.engine_row('y06', '1.1~0.1')
    a = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2)
    b = Z.phase_separate(t, u, y06.term, y06.q, K=4, M=2, abstraction=Y.factory('base'))
    assert a.verdict == b.verdict == 'separated' and a.cert == b.cert


# --- uniform ----------------------------------------------------------------------------------------------------------
def _all_separated(res):
    return len(res) == 33 and all(r.verdict == 'separated' and r.checked is True for r in res)


def test_uniform_y13_yatom_k4_m4_separates_all_33_rows():
    assert _all_separated(Z.uniform_rows('y13', 4, 4, abstraction=Y.factory('yatom')))


def test_uniform_y06_yatom_k4_m4_separates_all_33_rows():
    assert _all_separated(Z.uniform_rows('y06', 4, 4, abstraction=Y.factory('yatom')))


def test_uniform_yu09_yatom_k4_m4_separates_all_33_rows():
    assert _all_separated(Z.uniform_rows('yU09', 4, 4, abstraction=Y.factory('yatom')))


# --- controls ---------------------------------------------------------------------------------------------------------
def test_convertible_control_y13_yatom_not_separated(y13):
    t, _ = Z.engine_row('y13', '1.1~0.1')
    u = t
    for _ in range(11):
        u = P.step_at(u, P.lo_path(u))
    assert u != t
    r = Z.phase_separate(t, u, y13.term, y13.q, K=4, M=4, abstraction=Y.factory('yatom'))
    assert r.verdict in ('same', 'merged') and r.cert is None


def test_phase_off_y13_yatom_not_separated(y13):
    t, u = Z.engine_row('y13', '1.1~0.1')
    r = Z.phase_separate(t, u, y13.term, y13.q, K=4, M=2, mode='none', abstraction=Y.factory('yatom'))
    assert r.verdict != 'separated' and r.cert is None
