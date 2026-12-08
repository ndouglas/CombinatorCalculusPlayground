# Stage 461, Task 2 tests: the stream-phase census driver (stage461_census).
#
# * M selection: m_uniform(q) / m_pair(q, p) are the least M >= 2 not dividing q p (p = 1..3 / the row's p);
# * job selection: pass P runs on exactly the rows the prior U records did not separate with checked = True;
# * real jobs: a U job on y06 (its 33 rows, the driver's own check) and a P job on one y06 row; budget stops;
# * collect (deterministic gzip, run tags) and table on synthetic records: the union arithmetic over the Stage 452-454
#   union, checked = False rows not counted, the y with no separated row.
import gzip
import json
import os

import pytest

import stage447_sep as P
import stage452_kcensus as KC
import stage453_period as PP
import stage454_census as S4
import stage461_census as D
import stage461_phase as Z


# --- M selection ------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize('q, M', [(2, 5), (3, 4), (4, 5), (5, 4), (6, 5), (8, 5), (1, 4)])
def test_m_uniform(q, M):
    assert D.m_uniform(q) == M


def test_m_uniform_divides_no_qp():
    for q in range(1, 30):
        M = D.m_uniform(q)
        assert all((q * p) % M for p in (1, 2, 3))
        assert all(any((q * p) % m == 0 for p in (1, 2, 3)) for m in range(2, M))


@pytest.mark.parametrize('q, p, M', [(3, 1, 2), (3, 2, 4), (2, 1, 3), (2, 3, 4), (4, 2, 3), (6, 1, 4), (6, 2, 5),
                                     (8, 3, 5), (1, 1, 2)])
def test_m_pair(q, p, M):
    assert D.m_pair(q, p) == M


# --- caps -------------------------------------------------------------------------------------------------------------
def test_caps_default_is_stage453_default():
    assert D.caps_of('default') == PP.Caps()


def test_caps_raised_exceeds_default():
    r, d = D.caps_of('raised'), PP.Caps()
    assert all(a > b for a, b in zip(r, d))


def test_caps_unknown_rejected():
    with pytest.raises(ValueError):
        D.caps_of('huge')


# --- job selection ----------------------------------------------------------------------------------------------------
def _rec(x, verdict, checked, pas='U', caps='default'):
    s, i, a, b, lab = x
    r = KC._base(s, i, lab, P.parse(a), P.parse(b))
    r.update({'pass': pas, 'caps': caps, 'verdict': verdict, 'checked': checked})
    return r


@pytest.fixture(scope='module')
def rows():
    return KC.rows()


def test_select_u_one_job_per_y(rows):
    ys = D.select_u(rows)
    assert len(ys) == 84 and len(set(ys)) == 84


def test_select_u_only(rows):
    assert sorted(D.select_u(rows, only={'y06', 'y13'})) == ['y06', 'y13']


def test_select_p_drops_checked_u_separations_only(rows):
    y06 = [x for x in rows if KC.parse_label(x[4])[0] == 'y06']
    prior = [_rec(y06[0], 'separated', True), _rec(y06[1], 'separated', False), _rec(y06[2], 'cap', None),
             _rec(y06[3], 'timeout', None)]
    sel = D.select_p(rows, prior)
    keys = {(x[0], x[1]) for x in sel}
    assert (y06[0][0], y06[0][1]) not in keys
    assert {(x[0], x[1]) for x in y06[1:4]} <= keys
    assert len(sel) == len(rows) - 1


def test_select_p_ignores_p_records(rows):
    x = rows[0]
    assert len(D.select_p(rows, [_rec(x, 'separated', True, pas='P')])) == len(rows)


# --- real jobs (y06: fast) --------------------------------------------------------------------------------------------
@pytest.fixture(scope='module')
def u06():
    return D.task(('U', 'y06', 'default', 600, None))


def test_u_job_y06_records_33_rows(u06):
    assert len(u06) == 33 and {r['y'] for r in u06} == {'y06'}


def test_u_job_y06_all_separated_and_checked(u06):
    assert all(r['verdict'] == 'separated' and r['checked'] is True for r in u06)


def test_u_job_y06_uses_m_uniform(u06):
    assert {r['M'] for r in u06} == {4} and {r['K'] for r in u06} == {4}


def test_u_job_matches_uniform_rows(u06):
    ref = {r.lab: r.verdict for r in Z.uniform_rows('y06', 4, 4)}
    assert {'%d.%d~%d.%d' % (*r['a'], *r['b']): r['verdict'] for r in u06} == ref


def test_u_job_cap_marks_all_rows_cap():
    recs = D.task(('U', 'y06', 'tiny', 600, None))
    assert len(recs) == 33 and {r['verdict'] for r in recs} == {'cap'}


def test_u_job_timeout_is_budget_stop(monkeypatch):
    def slow(*a, **k):
        raise D.Guard()
    monkeypatch.setattr(Z, 'uniform_build', slow)
    recs = D.task(('U', 'y06', 'default', 600, None))
    assert {r['verdict'] for r in recs} == {'timeout'} and all(r['checked'] is None for r in recs)


def test_u_job_guard_during_row_checks_splits_separated_and_timeout(monkeypatch):
    real = P.check
    calls = []

    def guarded(cert, t, u):
        calls.append(1)
        if len(calls) > 5:
            raise D.Guard()
        return real(cert, t, u)
    monkeypatch.setattr(P, 'check', guarded)
    recs = D.task(('U', 'y06', 'default', 600, None))
    done = [r for r in recs if r['verdict'] == 'separated']
    assert len(recs) == 33
    assert len(done) == 5 and all(r['checked'] is True for r in done)
    assert all(r['verdict'] == 'timeout' and r['checked'] is None for r in recs if r not in done)


def test_u_job_rejected_certificate_recorded_unchecked(monkeypatch):
    monkeypatch.setattr(P, 'check', lambda cert, t, u: False)
    recs = D.task(('U', 'y06', 'default', 600, None))
    assert all(r['verdict'] == 'separated' and r['checked'] is False for r in recs)


def test_p_job_y06_row_separated_and_checked(rows):
    x = [x for x in rows if KC.parse_label(x[4])[0] == 'y06' and KC.parse_label(x[4])[2] == 1][0]
    (rec,) = D.task(('P', x, 'default', 600, None))
    assert rec['verdict'] == 'separated' and rec['checked'] is True
    assert rec['M'] == D.m_pair(Z.kernel_y('y06').q, 1) and rec['states'] > 0


def test_p_job_not_run_past_deadline(rows):
    import time
    (rec,) = D.task(('P', rows[0], 'default', 600, time.time() + 5))
    assert rec['verdict'] == 'not-run'


# --- merge / collect / table ------------------------------------------------------------------------------------------
def test_merged_budget_stop_superseded(rows):
    x = rows[0]
    cur, old = D.merged([_rec(x, 'timeout', None), _rec(x, 'separated', True)])
    assert len(cur) == 1 and cur[0]['verdict'] == 'separated' and len(old) == 1


def test_merged_duplicate_finished_raises(rows):
    x = rows[0]
    with pytest.raises(ValueError):
        D.merged([_rec(x, 'merged', None), _rec(x, 'separated', True)])


def test_merged_distinct_caps_kept(rows):
    x = rows[0]
    cur, _ = D.merged([_rec(x, 'cap', None), _rec(x, 'separated', True, caps='raised')])
    assert len(cur) == 2


def test_collect_deterministic_and_tagged(tmp_path, rows):
    src = tmp_path / 'u.jsonl'
    src.write_text(json.dumps(_rec(rows[0], 'separated', True)) + '\n')
    (tmp_path / 'a').mkdir()
    (tmp_path / 'b').mkdir()
    a, b = tmp_path / 'a' / 'c.gz', tmp_path / 'b' / 'c.gz'     # the gzip header carries the basename
    D.collect(str(a), ['u1=%s' % src])
    D.collect(str(b), ['u1=%s' % src])
    assert a.read_bytes() == b.read_bytes()
    (r,) = [json.loads(x) for x in gzip.open(str(a), 'rt')]
    assert r['run'] == 'u1'


@pytest.fixture(scope='module')
def prior_by(rows):
    r452, r453 = S4.load_prior()
    return S4.union(rows, r452, r453, KC.load([D.P454]))


def test_table_union_arithmetic(tmp_path, rows, prior_by):
    opn = [x for x in rows if not prior_by[(x[0], x[1])]]
    done = [x for x in rows if prior_by[(x[0], x[1])]]
    base = sum(1 for s in prior_by.values() if s)
    assert base == 2152
    recs = [_rec(opn[0], 'separated', True), _rec(opn[1], 'separated', False), _rec(done[0], 'separated', True),
            _rec(opn[2], 'merged', None), _rec(opn[3], 'separated', True, pas='P', caps='raised')]
    f = tmp_path / 'r.jsonl'
    f.write_text(''.join(json.dumps(r) + '\n' for r in recs))
    s = D.summary([str(f)])
    assert s['prior'] == 2152
    assert s['sep461'] == 3                       # opn[0], done[0], opn[3]; the checked = False row does not count
    assert s['new'] == 2                          # opn[0], opn[3]
    assert s['union'] == 2154
    txt = D.table([str(f)])
    assert 'union separated 2154 of 2772' in txt


def test_table_y_with_no_separated_row(tmp_path, rows):
    y06 = [x for x in rows if KC.parse_label(x[4])[0] == 'y06']
    f = tmp_path / 'r.jsonl'
    f.write_text(json.dumps(_rec(y06[0], 'separated', True)) + '\n')
    s = D.summary([str(f)])
    assert 'y06' not in s['none461'] and 'y13' in s['none461'] and len(s['none461']) == 83


# --- fix round: a guard inside the driver's own check is a budget stop ------------------------------------------------
def test_p_job_guard_during_driver_check_is_timeout(rows, monkeypatch):
    x = [x for x in rows if KC.parse_label(x[4])[0] == 'y06' and KC.parse_label(x[4])[2] == 1][0]
    real = P.check
    calls = []

    def check(cert, t, u):                 # phase_separate's own check passes; the driver's re-check is cut short
        calls.append(1)
        if len(calls) > 1:
            raise D.Guard()
        return real(cert, t, u)
    monkeypatch.setattr(P, 'check', check)
    (rec,) = D.task(('P', x, 'default', 600, None))
    assert rec['verdict'] == 'timeout' and rec['checked'] is None


def test_separated_without_check_is_a_budget_stop(rows):
    x = rows[0]
    cur, old = D.merged([_rec(x, 'separated', None, pas='P'), _rec(x, 'separated', True, pas='P')])
    assert len(cur) == 1 and cur[0]['checked'] is True and len(old) == 1


def test_select_redo_budget_stops_only(rows):
    recs = [_rec(rows[0], 'timeout', None, pas='P', caps='raised'), _rec(rows[1], 'separated', None, pas='P',
                                                                         caps='raised'),
            _rec(rows[2], 'cap', None, pas='P', caps='raised'), _rec(rows[3], 'not-run', None, pas='P', caps='raised'),
            _rec(rows[4], 'timeout', None, pas='U')]
    sel = D.select_redo(rows, recs, 'raised')
    assert [(x[0], x[1]) for x in sel] == [(r[0], r[1]) for r in rows[:2]] + [(rows[3][0], rows[3][1])]


# --- Stage 462: the abstraction variant (base | yatom | ysatom) -------------------------------------------------------
def test_u_job_records_variant_base_by_default(u06):
    assert {r['variant'] for r in u06} == {'base'}


def test_u_job_yatom_y13_separates_all_33_rows():
    recs = D.task(('U', 'y13', 'default', 600, None, 'yatom'))
    assert len(recs) == 33 and {r['variant'] for r in recs} == {'yatom'}
    assert all(r['verdict'] == 'separated' and r['checked'] is True for r in recs)


def test_p_job_yatom_records_variant(rows):
    x = [x for x in rows if KC.parse_label(x[4])[0] == 'y06' and KC.parse_label(x[4])[2] == 1][0]
    (rec,) = D.task(('P', x, 'default', 600, None, 'yatom'))
    assert rec['variant'] == 'yatom' and rec['verdict'] == 'separated' and rec['checked'] is True


def test_task_unknown_variant_rejected():
    with pytest.raises(ValueError):
        D.task(('U', 'y06', 'default', 600, None, 'bogus'))


def test_jobs_of_carries_variant():
    js = D.jobs_of('U', 'default', 1, None, variant='yatom', only={'y06', 'y13'})
    assert len(js) == 2 and {j[5] for j in js} == {'yatom'}


def test_merged_distinct_variants_kept(rows):
    x = rows[0]
    a, b = _rec(x, 'merged', None), _rec(x, 'separated', True)
    b['variant'] = 'yatom'
    cur, _ = D.merged([a, b])
    assert len(cur) == 2


def test_select_open_skips_prior_union_and_counted_records(rows, prior_by):
    opn = [x for x in rows if not prior_by[(x[0], x[1])]]
    recs = [_rec(opn[0], 'separated', True), _rec(opn[1], 'separated', True, pas='P'), _rec(opn[2], 'merged', None),
            _rec(opn[3], 'separated', False)]
    recs[1]['variant'] = 'yatom'
    keys = {(x[0], x[1]) for x in D.select_open(rows, recs)}
    assert len(keys) == len(opn) - 2
    assert (opn[0][0], opn[0][1]) not in keys and (opn[1][0], opn[1][1]) not in keys
    assert {(x[0], x[1]) for x in opn[2:4]} <= keys


def test_table_union_counts_a_row_once_across_variants(tmp_path, rows, prior_by):
    opn = [x for x in rows if not prior_by[(x[0], x[1])]]
    a, b, c = _rec(opn[0], 'separated', True), _rec(opn[0], 'separated', True), _rec(opn[1], 'separated', True)
    b['variant'] = c['variant'] = 'yatom'
    f = tmp_path / 'r.jsonl'
    f.write_text(''.join(json.dumps(r) + '\n' for r in (a, b, c)))
    s = D.summary([str(f)])
    assert s['union'] == 2154 and s['base_union'] == 2153 and s['gain'] == 1
    txt = D.table([str(f)])
    assert 'union separated 2154 of 2772' in txt
    assert 'newly separated relative to the 452-454 + base-variant union (2153): 1' in txt
