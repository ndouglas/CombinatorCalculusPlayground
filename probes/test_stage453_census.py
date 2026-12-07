# Tests for stage453_census: the summariser logic (residue classification, comparison with Stage 452, merging of
# records) and the unrolled ladder (equal to stage453_period.period_fast).
import gzip
import json

import pytest

import stage452_kcensus as KC
import stage453_census as C
import stage453_period as PR
import stage447_sep as P

Y06_ROW = 120                                   # rows() index of y06 n=0 p=1 1.1~0.1 (separated at (4,2) in Task 2)
Y06_33_13 = 1405                                # rows() index of y06 n=5 p=2 3.3~1.3 (merged at (4,2), separated (4,3))


def rec(y='y06', n=0, p=1, a=(1, 1), b=(0, 1), verdict='separated', K=4, m=2, tries=None, pas='main', i=0,
        s='S'):
    if tries is None:
        tries = [[K, m, verdict, 100]] if verdict == 'separated' else [[4, 2, 'merged', 100]]
    return {'set': s, 'i': i, 'y': y, 'n': n, 'p': p, 'a': list(a), 'b': list(b), 'verdict': verdict,
            'K': K if verdict == 'separated' else None, 'm': m if verdict == 'separated' else None,
            'states': 100 if verdict == 'separated' else None, 'tries': tries, 'pass': pas, 'rung': None,
            'caps': [1, 2, 3], 'sec': 1.0, 'checked': verdict == 'separated' or None}


# --- residue classification -------------------------------------------------------------------------------------------
def test_residue_distinct_when_j_differs_mod_m():
    assert C.residue_distinct([1, 1], [0, 1], 2)


def test_residue_distinct_when_b_differs_mod_m():
    assert C.residue_distinct([2, 2], [2, 3], 3)


def test_residue_equal_when_both_differences_divisible():
    assert not C.residue_distinct([2, 2], [0, 2], 2)          # y06 2.2~0.2 at m = 2 (Task 2 concern 1)


def test_residue_equal_mod_2_but_distinct_mod_3():
    assert C.residue_distinct([3, 3], [1, 3], 3) and not C.residue_distinct([3, 3], [1, 3], 2)


def test_beyond_residue_flags_separated_residue_equal_row():
    assert C.beyond_residue(rec(a=(2, 2), b=(0, 2), m=2))


def test_beyond_residue_ignores_residue_distinct_row():
    assert not C.beyond_residue(rec(a=(1, 1), b=(0, 1), m=2))


def test_beyond_residue_ignores_unseparated_row():
    assert not C.beyond_residue(rec(a=(2, 2), b=(0, 2), verdict='merged'))


def test_residue_merged_lists_only_distinct_merging_rungs():
    r = rec(a=(3, 3), b=(1, 3), verdict='separated', K=4, m=4,
            tries=[[4, 2, 'merged', 9], [4, 3, 'merged', 9], [4, 4, 'separated', 9]])
    assert C.residue_merged(r) == [(4, 3)]                    # 3.3~1.3: equal mod 2, distinct mod 3


def test_residue_merged_ignores_capped_rungs():
    r = rec(a=(1, 1), b=(0, 1), verdict='cap', tries=[[4, 2, 'cap', 'transitions']])
    assert C.residue_merged(r) == []


def test_j_only_when_b_agrees_mod_m():
    assert C.j_only(rec(a=(2, 2), b=(1, 2)), 2)


def test_j_only_false_when_b_differs_mod_m():
    assert not C.j_only(rec(a=(1, 1), b=(0, 2)), 2)


def test_sep_ks_collects_separating_k_per_y():
    rs = [rec(K=4, i=0), rec(K=5, i=1), rec(y='y07', verdict='cap', i=2)]
    assert dict(C.sep_ks(rs)) == {'y06': {4, 5}}


# --- verdict rule and the unrolled ladder -----------------------------------------------------------------------------
def test_combine_prefers_rejected_over_cap():
    assert C.combine([[4, 2, 'cap', 'x'], [4, 3, 'rejected', 1]]) == 'rejected'


def test_combine_cap_over_merged():
    assert C.combine([[4, 2, 'merged', 1], [4, 3, 'cap', 'x']]) == 'cap'


def test_combine_same_counts_as_merged():
    assert C.combine([[4, 2, 'same', 1], [4, 3, 'merged', 1]]) == 'merged'


def test_ladder_run_equals_period_fast_on_y06():
    s, i, a, b, lab = KC.rows()[Y06_33_13]
    t, u = P.parse(a), P.parse(b)
    ladder = [(4, 2), (4, 3), (4, 4)]                          # a merging rung, then the separating one (stop there)
    ref = PR.period_fast(t, u, ladder)
    tries, cur = [], [None]
    got = C.ladder_run(t, u, ladder, PR.Caps(), tries, cur)
    assert (got, tries, cur) == ((ref['verdict'], ref['K'], ref['m'], ref['states']), ref['tries'], [None])
    assert [x[2] for x in tries] == ['merged', 'separated']


def test_task_timeout_keeps_rung_reached():
    s, i, a, b, lab = KC.rows()[0]                             # compY n=0 p=1: (4,2) runs > 300 s (Task 2)
    r = C.task((s, i, a, b, lab, 'main', 2, None, None))
    assert (r['verdict'], r['rung'], r['tries']) == ('timeout', [4, 2], [])


def test_task_separated_is_checked():
    s, i, a, b, lab = KC.rows()[Y06_ROW]
    r = C.task((s, i, a, b, lab, 'main', 60, None, None))
    assert (r['verdict'], r['K'], r['m'], r['checked']) == ('separated', 4, 2, True)


# --- merging and comparison -------------------------------------------------------------------------------------------
def test_merged_budget_stop_superseded():
    cur, old = C.merged([rec(verdict='timeout'), rec(verdict='separated')])
    assert ([r['verdict'] for r in cur], len(old)) == (['separated'], 1)


def test_merged_duplicate_decided_row_raises():
    with pytest.raises(ValueError):
        C.merged([rec(verdict='merged'), rec(verdict='separated')])


def test_merged_keeps_passes_apart():
    cur, _ = C.merged([rec(verdict='cap'), rec(verdict='cap', pas='hard')])
    assert len(cur) == 2


def test_task_per_k_job_runs_only_that_k():
    s, i, a, b, lab = KC.rows()[Y06_ROW]
    r = C.task((s, i, a, b, lab, 'main', 60, None, [5]))
    assert (r['verdict'], r['K'], r['ks'], [x[0] for x in r['tries']]) == ('separated', 5, [5], [5])


def test_merged_keeps_per_k_jobs_apart():
    a, b = rec(verdict='cap', pas='hard'), rec(verdict='cap', pas='hard')
    a['ks'], b['ks'] = [4], [5]
    assert len(C.merged([a, b])[0]) == 2


def test_final_upgrades_row_separated_in_hard_pass():
    f = C.final([rec(verdict='cap'), rec(verdict='separated', K=7, m=2, pas='hard')])
    assert (f[('S', 0)]['verdict'], f[('S', 0)]['K']) == ('separated', 7)


def test_final_keeps_main_when_hard_fails():
    f = C.final([rec(verdict='cap'), rec(verdict='timeout', pas='hard')])
    assert (f[('S', 0)]['verdict'], f[('S', 0)]['pass']) == ('cap', 'main')


def test_final_picks_least_k_and_reports_open_below():
    full = rec(verdict='timeout', tries=[[4, 2, 'merged', 1]])
    k5, k6 = rec(K=5, m=3), rec(K=6, m=2)
    k5['ks'], k6['ks'] = [5], [6]
    f = C.final([full, k6, k5])[('S', 0)]
    assert (f['K'], f['m'], f['open_below']) == (5, 3, [4])        # K = 4 only partly finished: not excluded


def test_final_open_below_empty_when_smaller_k_finished():
    full = rec(verdict='timeout', tries=[[4, m, 'merged', 1] for m in (2, 3, 4, 5)])
    k5 = rec(K=5, m=2)
    k5['ks'] = [5]
    assert C.final([full, k5])[('S', 0)]['open_below'] == []


def test_final_undecided_row_shows_full_ladder_record():
    full = rec(verdict='timeout')
    k5 = rec(verdict='timeout')
    k5['ks'] = [5]
    f = C.final([k5, full])[('S', 0)]
    assert (f.get('ks'), len(f['jobs'])) == (None, 2)


def test_compare_new_and_lost():
    r453 = [rec(i=0), rec(i=1, verdict='cap'), rec(i=2)]
    r452 = [{'set': 'S', 'i': 0, 'verdict': 'separated'}, {'set': 'S', 'i': 1, 'verdict': 'separated'},
            {'set': 'S', 'i': 2, 'verdict': 'timeout'}]
    assert C.compare(r453, r452) == ([('S', 2)], [('S', 1)])


def test_hard_ys_adds_y_with_no_separated_row():
    rs = [rec(y='y06'), rec(y='yQ', verdict='cap', i=1), rec(y='yQ', verdict='merged', i=2)]
    assert C.hard_ys(rs) == ['y00', 'y14', 'y17', 'yQ']


def test_y_profile_ky_is_max_separating_k():
    rs = [rec(K=4, m=2, i=0), rec(K=6, m=3, i=1), rec(verdict='cap', i=2)]
    pr = C.y_profile(rs)
    assert (pr['kmin'], pr['ky'], pr['full'], dict(pr['m'])) == (4, 6, False, {2: 1, 3: 1})


def test_y_profile_ky_is_upper_bound_when_open():
    r = rec(K=5, m=2)
    r['open_below'] = [4]
    pr = C.y_profile([rec(K=4, i=0), dict(r, i=1)])
    assert (pr['ky'], pr['ky_ub'], pr['kmin_ub']) == (5, True, False)


def test_y_profile_ky_exact_when_no_row_open():
    pr = C.y_profile([rec(K=4, i=0), rec(K=5, i=1)])
    assert (pr['ky'], pr['ky_ub']) == (5, False)


def test_kfmt_marks_upper_bound():
    assert (C._kfmt(5, True), C._kfmt(4, False), C._kfmt(None, False)) == ('<=5', '4', '-')


def test_classify_merges_uses_only_the_given_records():
    merged_ = rec(i=0, a=(1, 1), b=(0, 1), verdict='timeout', tries=[[5, 2, 'merged', 1]])
    hard_sep = rec(i=1, K=5, m=2, pas='hard')
    _, sharp, hi = C.classify_merges([merged_])               # main only: y06 separates nothing in these records
    _, sharp2, hi2 = C.classify_merges([merged_, hard_sep])
    assert (len(sharp), len(hi), len(sharp2), len(hi2)) == (0, 0, 1, 1)


def test_dup_ys_groups_identical_row_sets():
    rows = [('S', 0, 'S S', 'S', 'K-recur:y01;s0=(1,1);n=0;p=1;1.1~0.1:saw2_no_recurrence'),
            ('S', 1, 'S S', 'S', 'K-recur:compA;s0=(1,1);n=0;p=1;1.1~0.1:saw2_no_recurrence'),
            ('S', 2, 'S (S S)', 'S', 'K-recur:y02;s0=(1,1);n=0;p=1;1.1~0.1:saw2_no_recurrence')]
    d = C.dup_ys(rows)
    assert (d, C.distinct(["y01", "compA", "y02"], d)) == ({"y01": "y01", "compA": "y01"}, 2)


def test_dup_ys_on_engine_rows():
    assert {y: r for y, r in C.dup_ys().items() if y != r} == {'compY': 'y04', 'holdY': 'y19'}


def test_table_reports_residue_counts(tmp_path):
    recs = [rec(i=0, a=(2, 2), b=(0, 2), m=2),                 # beyond residue
            rec(i=1, a=(1, 1), b=(0, 1), verdict='merged', tries=[[4, 2, 'merged', 5]])]   # distinct, merged
    p = tmp_path / 'r.jsonl'
    p.write_text(''.join(json.dumps(r) + '\n' for r in recs))
    p452 = tmp_path / 'k.jsonl.gz'
    with gzip.open(p452, 'wt') as f:
        for i, v in ((0, 'timeout'), (1, 'separated')):
            f.write(json.dumps({'set': 'S', 'i': i, 'y': 'y06', 'n': 0, 'p': 1, 'verdict': v}) + '\n')
    out = C.table([str(p)], str(p452))
    assert ('beyond residue [checked]: 1 separated' in out and 'merged at a rung (K, m) [measured] (the informative'
            ' failure): 1 records' in out and 'newly decided by 453 1, decided by 452 but not 453 1' in out)
