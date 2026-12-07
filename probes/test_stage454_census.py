# Tests for stage454_census: the summariser logic (open rows, the union over Stage 452 / 453 / 454 and the two lanes
# without double counting, per-y aggregation) and the pass selection. Synthetic records; one test reads the committed
# Stage 452 / 453 records (the 812 open rows).
import pytest

import stage452_kcensus as KC
import stage454_census as C


def lab(y, n, p, a=(1, 1), b=(0, 1)):
    return 'K-recur:%s;s0=(1,1);n=%d;p=%d;%d.%d~%d.%d:saw2_no_recurrence' % (y, n, p, *a, *b)


def row(i, y='y06', n=0, p=1):
    return ('S', i, 'S', 'SS', lab(y, n, p))


def r452(i, verdict='separated', y='y06'):
    return {'set': 'S', 'i': i, 'y': y, 'n': 0, 'p': 1, 'verdict': verdict}


def r453(i, verdict='separated', y='y06', pas='main', ks=None):
    return {'set': 'S', 'i': i, 'y': y, 'n': 0, 'p': 1, 'a': [1, 1], 'b': [0, 1], 'pass': pas, 'ks': ks,
            'verdict': verdict, 'K': 4 if verdict == 'separated' else None,
            'm': 2 if verdict == 'separated' else None, 'tries': [], 'rung': None}


def r454(i, pas='A', verdict='separated', y='y06'):
    return {'set': 'S', 'i': i, 'y': y, 'n': 0, 'p': 1, 'a': [1, 1], 'b': [0, 1], 'pass': pas,
            'lane': C.PASSES[pas][0], 'verdict': verdict, 'K': 4, 'm': None, 'tries': [], 'rung': None,
            'checked': True if verdict == 'separated' else None}


# --- open rows --------------------------------------------------------------------------------------------------------
def test_open_rows_exclude_rows_separated_by_452():
    rows = [row(0), row(1)]
    assert [x[1] for x in C.open_keys(rows, C.sep452([r452(0)]), set())] == [1]


def test_open_rows_exclude_rows_separated_by_453_any_job():
    rows = [row(0), row(1)]
    s3 = C.sep453([r453(1, 'timeout'), r453(1, 'separated', ks=[5])])
    assert [x[1] for x in C.open_keys(rows, set(), s3)] == [0]


def test_open_rows_keep_budget_stopped_and_undecided_rows():
    rows = [row(0), row(1)]
    s2 = C.sep452([r452(0, 'not-run'), r452(1, 'undecided(fast_K)')])
    assert len(C.open_keys(rows, s2, C.sep453([r453(0, 'timeout')]))) == 2


def test_open_rows_exclude_prior_454_separations():
    rows = [row(0), row(1)]
    assert [x[1] for x in C.open_keys(rows, set(), set(), C.sep454([r454(0, 'B42')]))] == [1]


def test_committed_records_leave_812_open_rows():
    r2, r3 = C.load_prior()
    assert len(C.open_keys(KC.rows(), C.sep452(r2), C.sep453(r3))) == 812


# --- selection --------------------------------------------------------------------------------------------------------
def test_lane_a_runs_only_on_y_the_452_lane_reaches():
    rows = [row(0, 'y08'), row(1, 'y00')]
    sel = C.select('A', rows, [r452(5, 'separated', 'y08')], [], ())
    assert [x[1] for x in sel] == [0]


def test_b42_skips_dense_and_explosion_y():
    rows = [row(0, 'y08'), row(1, 'y00'), row(2, 'y14'), row(3, 'yS04')]
    assert [x[1] for x in C.select('B42', rows, [], [], ())] == [0, 3]


def test_b52d_takes_only_dense_and_explosion_y():
    rows = [row(0, 'y08'), row(1, 'y00'), row(2, 'y14')]
    assert [x[1] for x in C.select('B52d', rows, [], [], ())] == [1, 2]


def test_b52_skips_rows_separated_by_a_prior_b42_record():
    rows = [row(0, 'y08'), row(1, 'y08')]
    sel = C.select('B52', rows, [], [], [r454(0, 'B42', y='y08'), r454(1, 'B42', 'merged', y='y08')])
    assert [x[1] for x in sel] == [1]


def test_alane_no_keeps_only_y_outside_lane_a():
    rows = [row(0, 'y00'), row(1, 'y21')]
    sel = C.select('B52d', rows, [r452(9, 'separated', 'y21')], [], (), alane=False)
    assert [x[1] for x in sel] == [0]


def test_unclassified_y_is_treated_as_sparse():
    assert C.ycls('yS04') == 'sparse(default)' and not C.heavy('yS04')


def test_duplicate_labels_share_the_class():
    assert C.ycls('compY') == C.ycls('y04') and C.ycls('holdY') == C.ycls('y19')


# --- union ------------------------------------------------------------------------------------------------------------
def test_union_counts_a_row_once_when_several_sources_separate_it():
    rows = [row(0)]
    by = C.union(rows, [r452(0)], [r453(0)], [r454(0, 'A'), r454(0, 'B52')])
    assert sum(bool(s) for s in by.values()) == 1


def test_union_records_every_source_of_a_row():
    by = C.union([row(0)], [r452(0)], [r453(0)], [r454(0, 'A'), r454(0, 'B52')])
    assert by[('S', 0)] == {'452', '453', '454A', '454B'}


def test_union_ignores_non_separated_454_records():
    by = C.union([row(0)], [], [], [r454(0, 'B42', 'timeout'), r454(0, 'A', 'undecided(fast_K)')])
    assert by[('S', 0)] == set()


def test_union_does_not_count_an_unchecked_separated_record():
    bad = dict(r454(0, 'B52'), checked=False)
    missing = {k: v for k, v in r454(1, 'A').items() if k != 'checked'}
    by = C.union([row(0), row(1)], [], [], [bad, missing])
    assert by[('S', 0)] == set() and by[('S', 1)] == set()
    assert C.sep454([bad, missing, r454(2, 'A')]) == {('S', 2)}


def test_union_later_record_supersedes_a_budget_stop():
    by = C.union([row(0)], [], [], [r454(0, 'B42', 'timeout'), r454(0, 'B42', 'separated')])
    assert by[('S', 0)] == {'454B'}


def test_union_rejects_a_duplicate_finished_record():
    with pytest.raises(ValueError):
        C.union([row(0)], [], [], [r454(0, 'B42', 'merged'), r454(0, 'B42', 'separated')])


def test_lanes_of_maps_sources_to_fast_and_period():
    assert C.lanes_of({'452', '454B'}) == {'fast', 'period'} and C.lanes_of({'454A'}) == {'fast'}


# --- per y ------------------------------------------------------------------------------------------------------------
def test_per_y_full_partial_none():
    rows = [row(0, 'y06'), row(1, 'y06'), row(2, 'y08'), row(3, 'y08'), row(4, 'y00')]
    by = C.union(rows, [r452(0), r452(1), r452(2, y='y08')], [], [])
    py = C.per_y(rows, by)
    assert (py['y06']['status'], py['y08']['status'], py['y00']['status']) == ('full', 'partial', 'none')


def test_per_y_counts_separated_rows_once():
    rows = [row(0, 'y08'), row(1, 'y08')]
    by = C.union(rows, [r452(0, y='y08')], [r453(0, y='y08')], [r454(0, 'B42', y='y08')])
    assert C.per_y(rows, by)['y08']['sep'] == 1


def test_per_y_lanes_union_over_rows():
    rows = [row(0, 'y08'), row(1, 'y08')]
    by = C.union(rows, [r452(0, y='y08')], [], [r454(1, 'B42', y='y08')])
    assert C.per_y(rows, by)['y08']['lanes'] == {'fast', 'period'}


# --- duplicate labels -------------------------------------------------------------------------------------------------
def test_twins_pairs_rows_run_under_both_labels():
    a, b = r454(0, 'B52d', 'timeout', 'y04'), r454(1, 'B52d', 'memory', 'compY')
    assert C.twins([a, b], {'compY': 'y04', 'y04': 'y04'}) == {('B52d', 'y04', 0, 1): ('timeout', 'memory')}


# --- rung display -----------------------------------------------------------------------------------------------------
def test_rung_of_a_capped_b_record_is_its_last_try():
    r = dict(r454(0, 'B42', 'cap'), tries=[[4, 2, 'cap', 'configs']])
    assert C._rung(r) == '(4,2)'


def test_rung_of_a_timed_out_a_record_is_its_round():
    assert C._rung(dict(r454(0, 'A', 'timeout'), rung=3, rounds=[])) == 'B3'


def test_rung_of_a_not_run_record_is_dash():
    assert C._rung(dict(r454(0, 'A', 'not-run'), rounds=[])) == '-'


def test_cap_kind_names_the_cap_reached():
    assert (C.cap_kind('states 3462 trans 455093 configs 15008405'), C.cap_kind('states 60013 trans 874044 configs 1'),
            C.cap_kind('states 9 trans 1500104 configs 2'), C.cap_kind('?')) == ('configs', 'states', 'trans', 'other')


# --- fix round 1: m = 3 on residue-equal rows, (E) ---------------------------------------------------------------------
def rowl(i, y, a, b):
    return ('S', i, 'S', 'SS', lab(y, 5, 2, a, b))


def test_res2eq_on_residue_equal_and_distinct_pairs():
    assert C.res2eq(lab('y08', 5, 2, (3, 3), (1, 3))) and not C.res2eq(lab('y08', 0, 1, (1, 1), (0, 1)))


def test_m3_passes_select_only_residue_equal_light_rows():
    rows = [rowl(0, 'y08', (3, 3), (1, 3)), rowl(1, 'y08', (1, 1), (0, 1)), rowl(2, 'y00', (3, 3), (1, 3))]
    assert [x[1] for x in C.select('B43', rows, [], [], ())] == [0]


def test_b53_skips_rows_b43_separated():
    rows = [rowl(0, 'y08', (3, 3), (1, 3)), rowl(1, 'y08', (4, 4), (2, 4))]
    assert [x[1] for x in C.select('B53', rows, [], [], [r454(0, 'B43', y='y08')])] == [1]


def test_res_eq_open_ignores_m3_separations():
    rows = [rowl(0, 'y08', (3, 3), (1, 3))]
    assert len(C.res_eq_open(rows, [], [], [r454(0, 'B43', y='y08')])) == 1


def test_ending_categories():
    assert (C.ending({'B42': 'merged', 'B52': 'merged'}), C.ending({'B42': 'timeout', 'B52': 'cap'}),
            C.ending({'B42': 'cap', 'B52': 'cap'}), C.ending({'B42': 'merged', 'B52': 'cap'})) == (
        'merged at both', 'B42 timeout, B52 cap', 'cap at both', 'cap at (5,2), merged at the other')


def test_e_section_counts_an_m3_separation_once():
    rows = [rowl(0, 'y08', (3, 3), (1, 3)), rowl(1, 'y08', (4, 4), (2, 4))]
    cur = [r454(0, 'B42', 'merged', 'y08'), r454(1, 'B42', 'merged', 'y08'), r454(0, 'B43', y='y08'),
           r454(1, 'B43', 'merged', 'y08'), r454(1, 'B53', 'merged', 'y08')]
    assert '    separated by m = 3 [checked]: 1 of 2; still open 1' in C.e_section(rows, [], [], cur)


def test_committed_records_give_54_residue_equal_open_rows():
    r2, r3 = C.load_prior()
    cur = C.merged(KC.load([C.os.path.join(C.HERE, 'prototypes', 'stage454', 'census.jsonl.gz')]))[0]
    assert len(C.res_eq_open(KC.rows(), r2, r3, cur)) == 54
