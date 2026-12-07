# Stage 458, Task 1 tests: the exact antichain reach closure (docs/superpowers/specs/2026-12-07-antichain-closure-
# design.md, Goals 1-2; docs/rta97-r25-recon-2026-12-07.md section 1).
#
# reach (the least pair set containing (sv, sv), closed under paired transitions) = U_t runs(t) x runs(t), and
# runs(t1 t2) = runs(t1) . runs(t2) is a monotone product; `_Completion.antichain_closure` enumerates the maximal
# reachable run-sets. These tests hold it to the reference closure `common_pairs_ref`:
#
# * the same reach on real automata (period K = 2 for every y, K = 3, the y06 (4, 2) row, Stage 447 G / value and
#   Stage 450 GF completions) and on random nondeterministic automata;
# * the early exit hits iff the target is in reach, and on a hit the witness term's runs (recomputed independently by
#   stage447_sep._ck_runs) contain both target states; every antichain member is runs of its recorded term;
# * a certificate built from the antichain reach passes check and equals the default-path certificate;
# * stage453_period.period_separate: the default path is unchanged and never touches the antichain code;
#   closure='antichain' gives the same verdicts and certificates;
# * the size cap raises AntichainCap (no partial answer).
import math
import random

import pytest

import stage447_sep as P
import stage450_gf as G
import stage452_kcensus as KC
import stage453_period as R

UNCAPPED = P.Budget(tmax=math.inf)
Y_K3 = ['holdY', 'y00', 'y02', 'y05', 'y06', 'y07', 'y13', 'y14', 'y15', 'y16', 'y18', 'y19', 'yC01', 'yC03',
        'yS00', 'yS03', 'yT01', 'yU00', 'yU01', 'yU02', 'yU03', 'yU04', 'yU05', 'yU06', 'yU07', 'yU08', 'yU09',
        'yX03']                       # as in test_stage454_fast: reference reach at (3, 2) takes < 2 s


# --- helpers ----------------------------------------------------------------------------------------------------------
def _engine_rows():
    out = {}
    for s, i, a, b, lab in KC.rows():
        y, n, p, sa, sb = KC.parse_label(lab)
        out[(y, tuple(sa), tuple(sb))] = (P.parse(a), P.parse(b))
    return out


ENGINE = _engine_rows()


def _row(y, sa=(1, 1), sb=(0, 1)):
    return ENGINE[(y, sa, sb)]


def _all_y():
    return sorted({y for (y, sa, sb) in ENGINE if (sa, sb) == ((1, 1), (0, 1))})


def _period(t, u, K, m):
    try:
        return R.tcomplete(t, u, R.TAbs(K, 1, m), R.Caps())
    except P.Cap:
        return None


def _rows_of(D):
    row = {}
    for (a, b), rs in D.items():
        for r in rs:
            row.setdefault(a, []).append((b, r))
    return row


def _completion(D):
    C = P._Completion(10 ** 9, 10 ** 9, 10 ** 9, math.inf)
    for (a, b), rs in D.items():
        for r in rs:
            C.add(a, b, r)
    return C


def _targets(full, n, rnd, k=4):
    """(sample of) targets in reach and outside it, off-diagonal first"""
    ins = sorted(p for p in full if p[0] != p[1])
    outs = [(a, b) for a in range(n) for b in range(n) if (a, b) not in full]
    return rnd.sample(ins, min(k, len(ins))) + rnd.sample(outs, min(k, len(outs)))


def _assert_hit_sound(C, sv, target, full):
    hit, w = C.common_pairs_antichain_until(sv, target)
    assert hit == (target in full)
    if hit:
        runs = P._ck_runs(sv, _rows_of(C.D), w, {})
        assert target[0] in runs and target[1] in runs
    else:
        assert w is None


def _assert_exact(C, sv, q1, q2, seed=0):
    """antichain reach == reference reach; early exit sound on (q1, q2) and on sampled targets"""
    full = C.common_pairs_ref(sv)
    assert C.common_pairs_antichain(sv) == full
    _assert_hit_sound(C, sv, (q1, q2), full)
    for tg in _targets(full, len(C.V), random.Random(seed), k=2):
        _assert_hit_sound(C, sv, tg, full)
    return (q1, q2) in full


# --- real automata ----------------------------------------------------------------------------------------------------
@pytest.mark.parametrize('batch', range(4))
def test_period_k2_every_y_antichain_equals_ref(batch):
    ys = _all_y()[batch::4]
    assert len(ys) >= 20
    for i, y in enumerate(ys):
        r = _period(*_row(y), 2, 2)
        assert r is not None
        _assert_exact(*r, seed=i)


@pytest.mark.parametrize('batch', range(2))
def test_period_k3_antichain_equals_ref(batch):
    merged = 0
    for i, y in enumerate(Y_K3[batch::2]):
        r = _period(*_row(y), 3, 2)
        assert r is not None
        merged += _assert_exact(*r, seed=i)
    assert merged >= 1                        # the (q1, q2) hit branch is exercised on real rows


def test_period_y06_k4_m2_antichain_equals_ref():
    C, sv, q1, q2 = _period(*_row('y06'), 4, 2)
    assert (len(C.V), C.ntr) == (639, 17401)
    assert not _assert_exact(C, sv, q1, q2)
    assert len(C.common_pairs_antichain(sv)) == 11353


def _set_rows(name, idx):
    rows = P.read_set(name)
    return [(P.parse(rows[i][0]), P.parse(rows[i][1])) for i in idx]


@pytest.mark.parametrize('h', [0, 1, 2])
def test_g_completion_antichain_equals_ref(h):
    n = 0
    for i, (t, u) in enumerate(_set_rows('refuted', range(12)) + _set_rows('twins', range(10))):
        try:
            r = P._g_complete(t, u, h, UNCAPPED)
        except P.Cap:
            continue
        n += 1
        _assert_exact(*r, seed=i)
    assert n >= 10


@pytest.mark.parametrize('level', ['K1', 'K2', 'K2W', 'K3W'])
def test_value_completion_antichain_equals_ref(level):
    n = 0
    for i, (t, u) in enumerate(_set_rows('refuted', range(12))):
        E, specs = P._v_specs(t, u)
        K, W = specs[level]
        try:
            r = P._v_complete(t, u, P._Abs(K, E, W), UNCAPPED)
        except P.Cap:
            continue
        n += 1
        _assert_exact(*r, seed=i)
    assert n >= 6


def test_gf_completion_antichain_equals_ref():
    import json
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    recs = [json.loads(line) for line in open(os.path.join(here, 'prototypes/stage450/round2_certs.jsonl'))]
    pairs = [(P.parse(r['cert']['t']), P.parse(r['cert']['u'])) for r in recs][:12]
    b = G.Bounds()
    n = 0
    for i, (t, u) in enumerate(pairs):
        W = G.watch(t, u)
        for (h, K) in [(0, 2), (0, 3), (1, 2)]:
            try:
                r = G.gf_complete(t, u, h, K, W, b)
            except P.Cap:
                continue
            n += 1
            _assert_exact(*r, seed=i)
    assert n >= 24


# --- random automata (nondeterministic rows) --------------------------------------------------------------------------
def _random_D(seed):
    """n states (2..14; every 4th seed 15..40), 1-3 targets per transition pair; leaf state 0 with (0, 0) defined so
    that reach is rarely trivial"""
    rnd = random.Random(seed)
    n = rnd.randint(2, 14) if seed % 4 else rnd.randint(15, 40)
    dens = rnd.uniform(0.05, 0.5) if n <= 14 else rnd.uniform(0.02, 0.12)
    D = {}
    for a in range(n):
        for b in range(n):
            if rnd.random() < dens:
                D[(a, b)] = set(rnd.randrange(n) for _ in range(rnd.randint(1, 3)))
    D.setdefault((0, 0), set()).add(rnd.randrange(n))
    return rnd, n, D


@pytest.mark.parametrize('block', range(4))
def test_random_antichain_equals_ref(block):
    nondet = multi = partial = 0
    for seed in range(block * 120, (block + 1) * 120):
        rnd, n, D = _random_D(seed)
        nondet += any(len(rs) >= 2 for rs in D.values())
        C = _completion(D)
        full = C.common_pairs_ref(0)
        masks, _, _ = C.antichain_closure(0)
        assert P.antichain_reach(masks) == full == C.common_pairs_antichain(0), seed
        multi += len(masks) >= 2
        partial += len(full) < n * n
        for tg in _targets(full, n, rnd, k=3) + [(rnd.randrange(n), rnd.randrange(n))]:
            _assert_hit_sound(C, 0, tg, full)
    assert nondet >= 60                       # nondeterministic rows are the norm, not the exception
    assert multi >= 40                        # pruning is exercised: antichains with several maximal sets
    assert partial >= 60                      # targets outside reach exist


def test_random_antichain_members_are_runs_of_their_terms():
    """every member X of the final antichain is runs(t) of its recorded term t, and no member contains another"""
    checked = 0
    for seed in range(480):
        rnd, n, D = _random_D(seed)
        C = _completion(D)
        masks, terms, hit = C.antichain_closure(0)
        assert hit is None
        row = _rows_of(D)
        for X, ti in masks.items():
            w = P.antichain_term(terms, ti)
            assert sum(1 << q for q in P._ck_runs(0, row, w, {})) == X
            checked += 1
        for X in masks:
            for Y in masks:
                assert X == Y or X & ~Y != 0
    assert checked >= 600


def test_trivial_target_and_negative_states():
    C = _completion({(0, 0): {1}})
    assert C.common_pairs_antichain_until(0, (0, 0)) == (True, P.S)
    hit, w = C.common_pairs_antichain_until(0, (1, 1))
    assert hit and w == (P.S, P.S)
    assert C.common_pairs_antichain_until(0, (0, 1)) == (False, None)
    with pytest.raises(ValueError):
        _completion({(0, -1): {1}}).common_pairs_antichain(0)


# --- the cap ----------------------------------------------------------------------------------------------------------
def test_cap_raises_not_partial():
    C, sv, q1, q2 = _period(*_row('y06'), 4, 2)
    with pytest.raises(P.AntichainCap, match='antichain'):
        C.common_pairs_antichain(sv, cap=10)
    with pytest.raises(P.AntichainCap):
        C.common_pairs_antichain_until(sv, (q1, q2), cap=10)
    assert issubclass(P.AntichainCap, P.Cap)


def test_cap_in_period_separate_is_a_cap_verdict(monkeypatch):
    t, u = _row('y06')
    monkeypatch.setattr(P, 'ANTICHAIN_MAXTERMS', 10)
    v, info = R.period_separate(t, u, 4, 2, closure='antichain')
    assert v == 'cap' and 'antichain' in info['reason']
    assert 'states' in info and 'trans' in info


# --- certificates and period_separate ---------------------------------------------------------------------------------
def test_cert_from_antichain_reach_passes_check_and_equals_default():
    t, u = _row('y06')
    C, sv, q1, q2 = _period(t, u, 4, 2)
    default = C.cert(sv, q1, q2, 'x')
    anti = default._replace(reach=tuple(sorted(C.common_pairs_antichain(sv))))
    assert anti == default
    assert P.check(anti, t, u) is True


@pytest.mark.parametrize('y, sa, sb, K, m, verdict', [
    ('y06', (1, 1), (0, 1), 4, 2, 'separated'),
    ('y06', (3, 3), (1, 3), 4, 2, 'merged'),
    ('y06', (3, 3), (1, 3), 4, 3, 'separated'),
    ('y00', (1, 1), (0, 1), 3, 2, 'merged'),
    ('yU00', (1, 1), (0, 1), 3, 2, 'merged'),
    ('yS03', (1, 1), (0, 1), 3, 2, 'merged'),
])
def test_period_separate_antichain_equals_default(y, sa, sb, K, m, verdict):
    t, u = _row(y, sa, sb)
    v, info = R.period_separate(t, u, K, m)
    v2, info2 = R.period_separate(t, u, K, m, closure='antichain')
    assert v == v2 == verdict
    assert info == info2                      # states, trans, and (if separated) the identical certificate
    if v == 'separated':
        assert P.check(info2['cert'], t, u) is True


def _boom(*a, **k):
    raise AssertionError('antichain code reached on the default path')


@pytest.mark.parametrize('y, sa, sb, K, m', [
    ('y06', (1, 1), (0, 1), 4, 2),
    ('y00', (1, 1), (0, 1), 3, 2),
])
def test_period_separate_default_never_touches_antichain(monkeypatch, y, sa, sb, K, m):
    t, u = _row(y, sa, sb)
    explicit = R.period_separate(t, u, K, m, closure='bitset')
    monkeypatch.setattr(P._Completion, 'antichain_closure', _boom)
    monkeypatch.setattr(P._Completion, 'common_pairs_antichain', _boom)
    monkeypatch.setattr(P._Completion, 'common_pairs_antichain_until', _boom)
    assert R.period_separate(t, u, K, m) == explicit


def test_period_separate_rejects_unknown_closure():
    t, u = _row('y06')
    with pytest.raises(ValueError):
        R.period_separate(t, u, 2, 2, closure='nope')
