# Stage 523 tests: R64's D-level MH head-hole certificates and the C-level certified-map certificates pinned in
# TwinMHCerts*.lean. Data: the committed fixtures probes/stage523_mhcerts_fixture.json (provenance in the file) and
# probes/stage521_headhole_fixture.json (placements). Checked here: the counts (147 + 147 distinct (σ_i, D) on 50 + 50
# D's for R63's 292 per side; 7,326 on 814 D's for the 14,652 widened instances; 1,704 C-level certificates); every
# certificate passes the emitter's own checker; the negative controls fail; the recorded hole labellings are hole
# exchanges; the filling comparison is live; the Θ(X, S) family certificates (14,430 distinct, X-shapes x, S S x and
# the five singletons, σ_i ∈ {23, 24, 25}, the hard placement excluded) pass and their neg_drop controls fail; the Lean
# files on disk are exactly what the emitter writes.
import collections, os
import stage517_routecert as R5
import stage523_mhcerts as M

F, PLACE = M.load()
X = {p: [M.entry(e, F, PLACE) for e in F[p]] for p in M.POPS}
TH = M.load_theta()
T = [M.entry_th(e, PLACE) for e in TH['certs']]
HARD = {'S (S S) S (S y0 (y1 S)) S', 'S (S S) S (S y1 (y0 S)) S'}


def distinct_D(p):
    return {R5.show(M.Dof(x['B'], 'y%d' % x['i'], R5.parse(x['tau']))) for x in X[p]}


def test_provenance():
    assert 'Python' in F['provenance'] and 'R62' in F['provenance']
    assert 'stage523_build_fixtures.py' in F['provenance'] and 'stage523_build_fixtures.py' in TH['provenance']


def test_tracked_only():
    # the emitter and this test never import the fixture builder (which reads untracked prototypes)
    import sys
    assert 'stage523_build_fixtures' not in sys.modules
    assert 'import stage523_build_fixtures' not in open(M.__file__).read()


def test_counts():
    assert [len(F[p]) for p in M.POPS] == [147, 147, 7326] and len(F['cmap']) == 1704
    assert [len(distinct_D(p)) for p in M.POPS] == [50, 50, 814]
    assert [sum(len(e['members']) for e in F[p]) for p in M.POPS] == [292, 292, 14652]


def test_members_distinct_and_states():
    for p in M.POPS:
        ms = [tuple(m) for e in F[p] for m in e['members']]
        keys = collections.Counter((e['si'], e['pair'], e['side'], tuple(m)) for e in F[p] for m in e['members'])
        assert max(keys.values()) == 1 and len(ms) == sum(keys.values())
    assert {e['si'] for p in ('side0', 'side1') for e in F[p]} == {23, 24, 25}
    assert {e['si'] for e in F['widened']} == set(R5.GOOD)


def test_all_certificates_pass():
    for p in M.POPS:
        assert collections.Counter(M.check_mh(x) for x in X[p]) == {'ok': len(X[p])}
    assert collections.Counter(M.check_cmap(c) for c in F['cmap']) == {'ok': 1704}


def test_negatives_fail():
    for p in M.POPS:
        assert all(M.check_mh(x, w='S', taus=[]) == 'bad_steps' for x in X[p])
        assert all(M.check_mh(x, beta=x['beta'][:-1], taus=[]) == 'not_y_ended' for x in X[p])
    assert all(M.check_cmap(dict(c, fin=1 - c['fin']), taus=[]) == 'wrong_final' for c in F['cmap'])


def test_orientations_are_hole_exchanges():
    # Python only (review m1): the second member of each entry is R62's placement swap01 C with the head hole flipped;
    # the kernel side is TwinMH.separates_swap, which needs no rows
    n = sum(len(M.orient_rows(x, PLACE)) for p in M.POPS for x in X[p])
    assert n == 145 + 145 + 7326


def test_applied_hole_and_base():
    assert collections.Counter(x['src'] for x in X['widened'])['NF'] > 0
    for p in M.POPS:
        for x in X[p]:
            assert M.H.min_args(x['B'], 'y%d' % (1 - x['i'])) >= 1


def test_fill_comparison_is_live():
    # head-hole filler S (state 0, outside ClsFH0 σ_i) breaks some routes on the filling
    hit = sum(1 for x in X['side0'] if M.check_mh(x, taus=['S']) == 'fill_mismatch')
    assert hit > 0


def test_lean_files_match_emitter():
    out, _ = M.build(F, PLACE)
    assert len(out) == 50
    for path, text in out.items():
        assert os.path.exists(path), path
        assert open(path).read() == text, path
    assert sum(len(t.encode()) for t in out.values()) < 15_000_000


def test_theta_counts_and_scope():
    C = TH['certs']
    assert len(C) == 14430 and all(len(e['members']) == 2 for e in C)
    assert collections.Counter(e['fn'] for e in C) == {'famX.jsonl': 6216, 'famSSv.jsonl': 7104, 'famC1.jsonl': 222,
                                                       'famC2.jsonl': 222, 'famC3.jsonl': 222, 'famC4.jsonl': 222,
                                                       'famC5.jsonl': 222}
    assert {e['si'] for e in C} == {23, 24, 25}
    assert not any(t in HARD for e in C for t, _ in e['members'])
    # X symbolic: the 28 states outside {0, 1, 2, 6, 11, 13}; S S v: all 32 states of v >= 2
    sx = {e['s'] for e in C if e['xg'] == 'x'}
    assert sx == set(range(2, 34)) - {2, 6, 11, 13}
    assert {e['s'] for e in C if e['xg'] == 'S S x'} == set(range(2, 34))
    # per (placement shape, σ_i): every X-row present (74 shapes = the 148 placements up to relabelling)
    per = collections.Counter((min(t for t, _ in e['members']), e['si']) for e in C)
    assert set(per.values()) == {28 + 32 + 5} and len(per) == 74 * 3


def test_theta_certificates_pass_and_negatives_fail():
    assert collections.Counter(M.check_th(x) for x in T) == {'ok': 14430}
    assert all(M.check_th(x, beta=x['beta'][:-1], taus=[]) == 'wrong_final' for x in T)
    assert all(M.check_th(dict(x, i=1 - x['i']), taus=[]) == 'not_applied' for x in T)
    assert all(M.check_th(dict(x, xg='y0'), taus=[]) == 'xg_has_c0' for x in T)
    assert len(M.theta_orient(T, PLACE)) == 74
