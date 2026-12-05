# Stage 447 tests: the regular separator probe (G0 completion, the independent TreeAut checker, the C33' ladder).
import pytest

import stage447_sep as X
import stage446_autgen as AG

TW1 = 'S (S (S S) S) (S S S)'
TW2 = 'S (S S (S S S)) (S (S S S) S)'
CAND = ('S S S (S (S (S (' + TW1 + ')))) (S (S S))', 'S S S (S (S (S (' + TW2 + ')))) (S (S S))')
FAST = X.Budget(g_levels=(0, 1), v_levels=('K2W',), tmax=5.0, ks=(4,), hnf_nodes=4, hnf_time=10.0)


def _cand():
    return X.parse(CAND[0]), X.parse(CAND[1])


def _rows(cert):
    n = cert.nstates
    rows = [[] for _ in range(n)]
    for (a, b, r) in cert.trans:
        rows[a].append((b, r))
    return [sorted(r) for r in rows]


def test_candidate1_separates():
    t, u = _cand()
    cert = X.separate(t, u, X.Budget())
    assert cert is not None and cert.level == 'G0'
    assert cert.steps_t == () and cert.steps_u == ()
    assert (cert.nstates, len(cert.trans)) == (32, 99)        # L14: 32 states / 99 transitions (V12: 83 / 372)
    assert X.check(cert, t, u)


def test_candidate1_cross_checked_by_stage446_checks():
    # the same certificate, re-checked by stage446_autgen's re-implementation of the TreeAut.lean Boolean checks
    t, u = _cand()
    cert = X.separate(t, u, X.Budget())
    T = _rows(cert)
    assert AG.closedS(cert.sv, T)[1] == 0
    assert AG.reachClosed(cert.sv, T, sorted(cert.reach)) == 0
    assert (cert.q1, cert.q2) not in set(cert.reach)
    t2 = AG.parse(CAND[0])
    u2 = AG.parse(CAND[1])
    assert cert.q1 in AG.runs(cert.sv, T, t2) and cert.q2 in AG.runs(cert.sv, T, u2)


@pytest.mark.parametrize('a, b', [
    ('(' + TW1 + ') S', '(' + TW2 + ') S'),                    # twin_app_joinable
    ('S S (S S) S S', 'S S (S S S) S'),                         # a term vs a reduct
    ('S S (S S S) S', 'S S (S S S S)'),                         # two reducts of one term
    ('S (S (S S) S S)', 'S (S (S S) (S (S S)))'),               # a term vs a reduct, under S
])
def test_controls_never_separated(a, b):
    t, u = X.parse(a), X.parse(b)
    assert X.joinsearch(t, u) is True                           # convertible
    verdict, steps, cert = X.ladder(t, u, 4, FAST)
    assert verdict == 'unseparated' and cert is None


def test_checker_rejects_mutation():
    t, u = _cand()
    cert = X.separate(t, u, X.Budget())
    assert X.check(cert, t, u)
    rejected = 0
    for i in range(len(cert.trans)):
        mut = cert._replace(trans=cert.trans[:i] + cert.trans[i + 1:])
        if not X.check(mut, t, u):
            rejected += 1
    assert rejected >= 1
    # a deletion that breaks closedS (an S-configuration loses its only contractum run) is rejected
    T = _rows(cert)
    broke = None
    for i, (a, b, r) in enumerate(cert.trans):
        T2 = _rows(cert._replace(trans=cert.trans[:i] + cert.trans[i + 1:]))
        if AG.closedS(cert.sv, T2)[1] > 0:
            broke = i
            break
    assert broke is not None
    assert not X.check(cert._replace(trans=cert.trans[:broke] + cert.trans[broke + 1:]), t, u)
    # (q1, q2) in reach, or a reach pair needed for closure removed: rejected
    assert not X.check(cert._replace(reach=cert.reach + ((cert.q1, cert.q2),)), t, u)
    assert not X.check(cert._replace(reach=tuple(p for p in cert.reach if p != (cert.sv, cert.sv))), t, u)


def test_checker_rejects_bad_step():
    t, u = _cand()
    cert = X.separate(t, u, X.Budget())
    assert not X.check(cert._replace(steps_t=('R',)), t, u)     # position R of t is S (S S): not a redex


def test_ladder_refuted_pair():
    # fail7: a Stage 413 refuted pair (S (S (S X)) vs S (S (S Y))) that L14's direct ladder could not separate
    a, b = 'S (S (S (S (S S) S S S S)))', 'S (S (S (S (S S S (S S)) S S)))'
    t, u = X.parse(a), X.parse(b)
    bud = FAST._replace(g_levels=(0, 1, 2, 3))
    assert X.separate(t, u, bud) is None                        # no direct separation at this budget
    verdict, steps, cert = X.ladder(t, u, 4, bud)
    assert verdict == 'reducts' and steps == 4 and cert.level == 'G3'
    assert len(cert.steps_t) == 4 and len(cert.steps_u) == 4
    assert X.check(cert, t, u)
    t4, u4 = X.replay(t, cert.steps_t), X.replay(u, cert.steps_u)
    assert (t4, u4) != (t, u)


def test_ladder_hnf_lifting():
    # M15's numeral reader F(j, b) = T_j c (T_{b+1} c) S: F(2, 1) vs F(1, 1) descends one hnf layer to F(1,1) vs F(0,1)
    t, u = X.fjb(2, 1), X.fjb(1, 1)
    verdict, steps, cert = X.ladder(t, u, 4, X.Budget(g_levels=(0,), v_levels=('K3Wall',), ks=(), hnf_time=40.0))
    assert verdict == 'hnf'
    assert X.check(cert, t, u)


def test_shape_separation():
    # S (S S) (an hnf with 1 argument) vs S S S (S S), whose hnf S (S S) (S (S S)) (one step) has 2 arguments:
    # separated by hnf arity alone
    t, u = X.parse('S (S S)'), X.parse('S S S (S S)')
    verdict, steps, cert = X.ladder(t, u, 0, X.Budget(g_levels=(), v_levels=(), ks=()))
    assert verdict == 'hnf' and cert.level == 'shape'
    assert X.check(cert, t, u)
