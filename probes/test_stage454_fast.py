# Stage 454, Task 1 tests: the semantics-preserving speedups in stage447_sep (docs/superpowers/specs/
# 2026-12-06-fast-completion-design.md, Goal 1) against the pre-454 code kept as `_Completion.run_ref`,
# `_Completion.common_pairs_ref` and `check_ref`.
#
# * the same automaton: states (numbering included), transitions, transition and configuration counts, accepted states,
#   on engine rows of every y (period completion, K = 2 and 3), the y06 (4, 2) row, Stage 447 G / value completions
#   and Stage 450 GF completions;
# * the same reach (fast bitset closure = reference closure), and the early-exit query agrees with membership;
# * check = check_ref on the committed Stage 449 / 450 / 452 certificates (accepted) and on tampered copies of them
#   (rejected by both);
# * stage453_period.period_separate with the early exit = the pre-454 period_separate (verdict and certificate).
import gzip
import json
import math
import os

import pytest

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage452_fast as F
import stage452_kcensus as KC
import stage453_period as R

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_FILES = [('prototypes/stage449/fkb_frontier_certs.jsonl', D.Cert),
              ('prototypes/stage450/round2_certs.jsonl', D.Cert),
              ('prototypes/stage452/lift_q19_certs.jsonl.gz', F.LiftCert)]
BIG_TRANS = 5000                      # committed certificates above this size are skipped (check_ref takes ~50 s)

Y_K3 = ['holdY', 'y00', 'y02', 'y05', 'y06', 'y07', 'y13', 'y14', 'y15', 'y16', 'y18', 'y19', 'yC01', 'yC03',
        'yS00', 'yS03', 'yT01', 'yU00', 'yU01', 'yU02', 'yU03', 'yU04', 'yU05', 'yU06', 'yU07', 'yU08', 'yU09',
        'yX03']                       # the y whose reference reach at (3, 2) takes < 2 s (dense y00, sparse yT01 incl.)
UNCAPPED = P.Budget(tmax=math.inf)    # count caps only: no verdict depends on time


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


def _build(fn, ref):
    """fn() -> (C, sv, q1, q2) with run (fast) or run_ref; ('cap', message) if a count cap was hit"""
    with pytest.MonkeyPatch.context() as mp:
        if ref:
            mp.setattr(P._Completion, 'run', P._Completion.run_ref)
        try:
            return fn()
        except P.Cap as e:
            return ('cap', str(e))


def _assert_same_automaton(fn):
    """fast and reference completions identical; returns the fast one (or None if both capped identically)"""
    fast, ref = _build(fn, False), _build(fn, True)
    if fast[0] == 'cap' or ref[0] == 'cap':
        assert fast == ref
        return None
    (C1, sv1, a1, b1), (C2, sv2, a2, b2) = fast, ref
    assert (sv1, a1, b1) == (sv2, a2, b2)
    assert C1.V == C2.V                       # states, numbering included
    assert C1.D == C2.D                       # transitions
    assert (C1.ntr, C1.ncf) == (C2.ntr, C2.ncf)   # the same configurations were examined
    return fast


def _assert_same_reach(C, sv, q1, q2):
    full = C.common_pairs_ref(sv)
    assert C.common_pairs(sv) == full
    part, hit = C.common_pairs_until(sv, (q1, q2))
    assert hit == ((q1, q2) in full)
    if hit:
        assert (q1, q2) in part and part <= full
    else:
        assert part == full


def _period(t, u, K, m):
    return lambda: R.tcomplete(t, u, R.TAbs(K, 1, m), R.Caps())


# --- (a) + (b): the same automaton and the same reach -----------------------------------------------------------------
def _all_y():
    return sorted({y for (y, sa, sb) in ENGINE if (sa, sb) == ((1, 1), (0, 1))})


def test_engine_rows_cover_every_y():
    assert len(_all_y()) == 84


@pytest.mark.parametrize('batch', range(4))
def test_period_k2_every_y_same_automaton_and_reach(batch):
    ys = _all_y()[batch::4]
    for y in ys:
        t, u = _row(y)
        r = _assert_same_automaton(_period(t, u, 2, 2))
        assert r is not None
        _assert_same_reach(*r)


@pytest.mark.parametrize('batch', range(2))
def test_period_k3_same_automaton_and_reach(batch):
    for y in Y_K3[batch::2]:
        t, u = _row(y)
        r = _assert_same_automaton(_period(t, u, 3, 2))
        assert r is not None
        _assert_same_reach(*r)


def test_period_y06_k4_m2_same_automaton_and_reach():
    t, u = _row('y06')
    C, sv, q1, q2 = _assert_same_automaton(_period(t, u, 4, 2))
    assert (len(C.V), C.ntr) == (639, 17401)
    _assert_same_reach(C, sv, q1, q2)
    assert len(C.common_pairs(sv)) == 11353


def _set_rows(name, idx):
    rows = P.read_set(name)
    return [(P.parse(rows[i][0]), P.parse(rows[i][1])) for i in idx]


@pytest.mark.parametrize('h', [0, 1, 2])
def test_g_completion_same_automaton_and_reach(h):
    pairs = _set_rows('refuted', range(12)) + _set_rows('twins', range(10))
    for t, u in pairs:
        r = _assert_same_automaton(lambda: P._g_complete(t, u, h, UNCAPPED))
        if r is not None:
            _assert_same_reach(*r)


@pytest.mark.parametrize('level', ['K1', 'K2', 'K2W', 'K3W'])
def test_value_completion_same_automaton_and_reach(level):
    """the value fix picks min(D[(qx, qz)]): sensitive to state numbering, hence to the configuration order"""
    n = 0
    for t, u in _set_rows('refuted', range(12)):
        E, specs = P._v_specs(t, u)
        K, W = specs[level]
        r = _assert_same_automaton(lambda: P._v_complete(t, u, P._Abs(K, E, W), UNCAPPED))
        if r is not None:
            n += 1
            _assert_same_reach(*r)
    assert n >= 6


def test_gf_completion_same_automaton_and_reach():
    recs = [json.loads(line) for line in open(os.path.join(HERE, 'prototypes/stage450/round2_certs.jsonl'))]
    pairs = [(P.parse(r['cert']['t']), P.parse(r['cert']['u'])) for r in recs][:12]
    b = G.Bounds()
    n = 0
    for t, u in pairs:
        W = G.watch(t, u)
        for (h, K) in [(0, 2), (0, 3), (1, 2)]:
            r = _assert_same_automaton(lambda: G.gf_complete(t, u, h, K, W, b))
            if r is not None:
                n += 1
                _assert_same_reach(*r)
    assert n >= 24


def test_sv_index_lists_the_scan_order():
    """_sv_preds(p) = the leaf predecessors of p in R[p]'s iteration order, for every state (y00 at (3, 2))"""
    t, u = _row('y00')
    C, sv, q1, q2 = _build(_period(t, u, 3, 2), False)
    multi = 0
    for p in range(len(C.V)):
        scan = [qx for (p3, qx) in C.R.get(p, ()) if p3 == sv]
        assert list(C._sv_preds(p)) == scan
        multi += len(scan) >= 2
    assert multi >= 1                         # the scan branch is exercised


def test_common_pairs_until_trivial_target_and_none():
    t, u = _row('y06')
    C, sv, q1, q2 = _build(_period(t, u, 2, 2), False)
    assert C.common_pairs_until(sv, (sv, sv)) == ({(sv, sv)}, True)
    assert C.common_pairs_until(sv) == (C.common_pairs_ref(sv), False)


# --- (b) wired into period_separate: early exit only for 'merged'; the certificate carries the full reach -------------
def _period_separate_ref(t, u, K, m):
    """the pre-454 period_separate on the reference code: (verdict, cert)"""
    C, sv, q1, q2 = _build(_period(t, u, K, m), True)
    if q1 == q2:
        return 'same', None
    reach = C.common_pairs_ref(sv)
    if (q1, q2) in reach:
        return 'merged', None
    trans = tuple(sorted((a, b, r) for (a, b), rs in C.D.items() for r in rs))
    cert = P.Cert(sv, trans, tuple(sorted(reach)), q1, q2, (), (), 'period:K=%d,m=%d,thr=%d' % (K, m, 1), len(C.V))
    return ('separated' if P.check_ref(cert, t, u) is True else 'rejected'), cert


@pytest.mark.parametrize('y, sa, sb, K, m, verdict', [
    ('y06', (1, 1), (0, 1), 4, 2, 'separated'),
    ('y06', (3, 3), (1, 3), 4, 2, 'merged'),
    ('y06', (3, 3), (1, 3), 4, 3, 'separated'),
    ('y00', (1, 1), (0, 1), 3, 2, 'merged'),
    ('yU00', (1, 1), (0, 1), 3, 2, 'merged'),
    ('yS03', (1, 1), (0, 1), 3, 2, 'merged'),
])
def test_period_separate_early_exit_equals_reference(y, sa, sb, K, m, verdict):
    t, u = _row(y, sa, sb)
    v, info = R.period_separate(t, u, K, m)
    v_ref, cert_ref = _period_separate_ref(t, u, K, m)
    assert v == v_ref == verdict
    if v == 'separated':
        assert info['cert'] == cert_ref       # built from the full reach, not a partial one


# --- (c): check = check_ref on accepted and tampered certificates -----------------------------------------------------
def _committed():
    out = []
    for path, cls in CERT_FILES:
        p = os.path.join(HERE, path)
        op = gzip.open if p.endswith('.gz') else open
        for line in op(p, 'rt'):
            if not line.strip():
                continue
            c = json.loads(line)['cert']
            if c['verdict'] != 'separated' or len(c['leaf']['trans']) > BIG_TRANS:
                continue
            out.append((path, cls.from_json(c), P.parse(c['t']), P.parse(c['u'])))
    return out


@pytest.fixture(scope='module')
def committed():
    out = []
    for path, cc, t, u in _committed():
        out.append((path, cc.root(), t, u))
    return out


def test_committed_certificate_count(committed):
    assert len(committed) >= 150


def test_committed_root_identical_under_reference_reach(committed):
    """root() recomputes lifted reaches with common_pairs; the reference closure gives the same certificates"""
    roots = [c for (_, c, _, _) in committed]
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(P._Completion, 'common_pairs', P._Completion.common_pairs_ref)
        ref = [cc.root() for (_, cc, _, _) in _committed()]
    assert roots == ref


def test_check_equals_check_ref_on_accepted(committed):
    for path, c, t, u in committed:
        assert P.check(c, t, u) is True, path
        assert P.check_ref(c, t, u) is True, path


def test_check_equals_check_ref_on_regenerated_period_cert():
    t, u = _row('y06')
    v, info = R.period_separate(t, u, 4, 2)
    assert v == 'separated'
    c = info['cert']
    assert P.check(c, t, u) is True and P.check_ref(c, t, u) is True
    for kind in TAMPERS:
        bad = TAMPERS[kind](c)
        if bad is not None:
            assert P.check(bad, t, u) is False and P.check_ref(bad, t, u) is False, kind


def _redirect(c):
    """one transition into q1 redirected to the EXISTING state q2 (not a fresh one, not a deletion)"""
    trans = set(c.trans)
    for (a, b, r) in c.trans:
        if r == c.q1 and (a, b, c.q2) not in trans:
            return c._replace(trans=tuple(sorted((trans - {(a, b, r)}) | {(a, b, c.q2)})))
    return None


def _reach_removed(c):
    """one reach pair other than (sv, sv) removed: reach is the least closed set, so closure must fail"""
    keep = [p for p in c.reach if p != (c.sv, c.sv)]
    if not keep:
        return None
    drop = keep[len(keep) // 2]
    return c._replace(reach=tuple(p for p in c.reach if p != drop))


def _sv_removed(c):
    return c._replace(reach=tuple(p for p in c.reach if p != (c.sv, c.sv)))


def _step_edited(c):
    """a recorded step moved to a position that does not exist (the replay must fail)"""
    if c.steps_t:
        return c._replace(steps_t=c.steps_t[:-1] + (c.steps_t[-1] + 'L' * 300,))
    return c._replace(steps_t=('R' * 300,))


def _swapped(c):
    return c._replace(q1=c.q2, q2=c.q1)


def _merged(c):
    return c._replace(reach=c.reach + ((c.q1, c.q2),))


def _garbage(c):
    return c._replace(reach=c.reach + (('x', 0),))


def _closedS_holds(c):
    """closedS written out independently of check (a plain scan): for every sv-chain (sv,qx)->p2, (qy,p2)->p1,
    (qz,p1)->q some a in delta(qx,qz), b in delta(qy,qz) has the transition (a,b)->q"""
    tr = set((int(a), int(b), int(r)) for (a, b, r) in c.trans)
    sv = int(c.sv)
    out = {}
    for (a, b, r) in tr:
        out.setdefault(a, []).append((b, r))
    for (qx, p2) in out.get(sv, ()):
        for (qy, p1) in out.get(p2, ()):
            for (qz, q) in out.get(p1, ()):
                As = [r for (b, r) in out.get(qx, ()) if b == qz]
                Bs = [r for (b, r) in out.get(qy, ()) if b == qz]
                if not any((a, b, q) in tr for a in As for b in Bs):
                    return False
    return True


def _drop_closedS_witness(c):
    """drop the ONLY transition that witnesses one closedS obligation, so closedS fails (and nothing else is touched)"""
    tr = set((int(a), int(b), int(r)) for (a, b, r) in c.trans)
    sv = int(c.sv)
    out = {}
    for (a, b, r) in tr:
        out.setdefault(a, []).append((b, r))
    for (qx, p2) in out.get(sv, ()):
        for (qy, p1) in out.get(p2, ()):
            for (qz, q) in out.get(p1, ()):
                As = [r for (b, r) in out.get(qx, ()) if b == qz]
                Bs = [r for (b, r) in out.get(qy, ()) if b == qz]
                W = [(a, b) for a in As for b in Bs if (a, b, q) in tr]
                if len(W) == 1:
                    a, b = W[0]
                    return c._replace(trans=tuple(sorted(tr - {(a, b, q)})))
    return None


TAMPERS = {'redirect': _redirect, 'reach_removed': _reach_removed, 'sv_removed': _sv_removed,
           'step_edited': _step_edited, 'swapped': _swapped, 'merged': _merged, 'garbage': _garbage,
           'drop_closedS': _drop_closedS_witness}


@pytest.mark.parametrize('kind', sorted(TAMPERS))
def test_check_and_check_ref_both_reject_tampered(committed, kind):
    n = 0
    for path, c, t, u in committed:
        bad = TAMPERS[kind](c)
        if bad is None:
            continue
        n += 1
        assert P.check(bad, t, u) is False, (kind, path)
        assert P.check_ref(bad, t, u) is False, (kind, path)
        if kind == 'drop_closedS':      # closedS is THE failing condition: it held before and fails after
            assert _closedS_holds(c) and not _closedS_holds(bad), path
    assert n >= (20 if kind == 'drop_closedS' else 100)


def test_step_edit_to_other_valid_position_agrees(committed):
    """a step edit that may stay valid (last step's final direction flipped): the verdicts agree, whatever they are"""
    n = 0
    for path, c, t, u in committed:
        if not c.steps_t or not c.steps_t[-1]:
            continue
        s = c.steps_t[-1]
        bad = c._replace(steps_t=c.steps_t[:-1] + (s[:-1] + ('R' if s[-1] == 'L' else 'L'),))
        assert P.check(bad, t, u) == P.check_ref(bad, t, u), path
        n += 1
    assert n >= 50


def test_negative_and_out_of_range_states_agree(committed):
    for path, c, t, u in committed[:40]:
        for bad in (c._replace(reach=c.reach + ((-1, c.sv),)),
                    c._replace(trans=c.trans + ((c.sv, c.sv, 10 ** 6),)),
                    c._replace(trans=c.trans + ((-3, c.sv, c.q1),))):
            assert P.check(bad, t, u) == P.check_ref(bad, t, u), path
