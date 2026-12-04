# Stage 444 tests: the C32-deep probe (the canonical peel recursion on residuals; the monotonicity harness).
import stage444_deep as D


def test_hand_example_nf_exposure():
    # the engine S S S (S (S S S)) S with Y planted for y = S (S S S) (position LR): the level-1 item is
    # S (S Y S) (S (S Y S)), already a normal form; Y is the first argument of S one hnf peel below it (E1, peel 1)
    t, p = 'S S S (S (S S S)) S', 'LR'
    st = D.Store(); term = st.parse(t); sub = D.at(st, term, p)
    res = D.run(st, D.replace_at(st, term, p, D.Y), sub)
    assert st.show(D.first_item(res)[3]) == 'S (S Y S) (S (S Y S))'
    r = D.deep_trace(t, p)
    assert (r['outcome'], r['levels'], r['shape'], r['peel']) == ('nf', 1, 'E1', 1)


def test_absorbed_example():
    # S (S S S) S (S S S) with Y = the bare S at LR: every residual is applied before any permanent item carries
    r = D.deep_trace('S (S S S) S (S S S)', 'LR')
    assert (r['outcome'], r['levels'], r['why']) == ('absorbed', 1, 'run')


def test_deeper_example():
    # S (S S) S (S S S) S with Y = S at R: the level-1 item (shape R) passes Y on through an hnf argument;
    # level 2 exposes it at a normal-form node (E2)
    r = D.deep_trace('S (S S) S (S S S) S', 'R')
    assert (r['outcome'], r['levels'], r['shape']) == ('nf', 2, 'E2')
    assert [x['shape'] for x in r['per_level']] == ['R', 'E2']
    assert r['per_level'][0]['next'] == 'H'


def test_small_terms_are_the_h8_prefix():
    ts = D.small_terms()
    assert len(ts) == 20
    assert ts[0][1] == 'S (S S S) S (S S S)' and ts[-1][1] == 'S S S (S S S) (S S S)'


def test_level_counts_small():
    recs = D.census(D.small_terms(), poscap=10 ** 9)
    assert len(recs) == 144
    assert D.outcome_counts(recs) == {('absorbed', 1): 69, ('absorbed', 2): 5, ('budget', 10): 7, ('nf', 1): 22,
                                      ('nf', 2): 18, ('nf', 3): 7, ('nf', 5): 5, ('nf', 10): 11}


def test_monotonicity_detects_planted_violation():
    good = [('a', [5, 3, 1]), ('b', [9, 2])]
    assert D.monotonicity(good)['strict']
    bad = good + [('c', [4, 4, 6])]
    mo = D.monotonicity(bad)
    assert (mo['transitions'], mo['dec'], mo['eq'], mo['inc']) == (5, 3, 1, 1)
    assert not mo['strict'] and not mo['never_increases']
    assert mo['ex_inc'] == [('c', 2, 4, 6)] and mo['ex_eq'] == [('c', 1, 4, 4)]


def test_level_sequences_use_items_only():
    recs = [dict(per_level=[dict(level=1, shape='R', size=9), dict(level=2, shape='E1', size=4), dict(level=3)])]
    assert [s for _, s in D.level_sequences(recs, 'shape')] == [[3, 1]]
    assert [s for _, s in D.level_sequences(recs, 'size')] == [[9, 4]]


def test_ua_stats_counts_unapplied_copies():
    st = D.Store()
    c = st.parse('S (Y S) (S Y (S S Y))')      # Y S is applied; the two others are unapplied
    assert D.ua_stats(st, c) == (2, 3)
    assert D.classify_item(st, c) == ('E1', 1)
