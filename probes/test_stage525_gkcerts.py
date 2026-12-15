# Stage 525 tests: Gross–Knuth certificates pinned in TwinGKCerts*.lean. Data: the committed fixture
# probes/stage525_gkcerts_fixture.json (provenance in the file). Checked here: the iterate histograms agree with the
# reviewer's census (N ≤ 9) and the frontier iterates with gk_frontier.out; the population is Stage 517's (same terms);
# every certificate passes the emitter's checker (fill comparison on a stride); the negative controls fail; the checker
# is live (a wrong route or a wrong iterate is caught; a non-ClsFH0 filler breaks some route); C67's reduct and B-core
# facts; the Lean files on disk are exactly what the emitter writes.
import collections, os
import stage517_routecert as R5
import stage525_gkcerts as G

FX = G.load_fixture()
P = G.populations()


def test_provenance():
    assert 'review_r65' in FX['provenance'] and 'Python' in FX['provenance']


def test_counts_and_histograms_match_reviewer():
    for n in range(1, G.NMAX + 1):
        h = collections.Counter(str(e['k']) for e in P[n])
        assert dict(h) == FX['census_hist'][str(n)], n
    assert [len(P[n]) for n in range(1, 10)] == [1, 1, 3, 8, 26, 84, 293, 1032, 3756]
    assert sum(len(P[n]) for n in range(1, 10)) * 9 == 46_836


def test_population_is_stage517s():
    for n in range(1, G.NMAX + 1):
        assert sorted(map(R5.show, (e['t'] for e in P[n]))) == sorted(map(R5.show, R5.population(n)))
        assert len(G.oneY(n)) == n * len(G.pure(n))


def test_frontier_and_c67():
    assert [e['k'] for e in P['frontier']] == FX['frontier_iterates']
    assert all(R5.size(e['t']) == 12 and not R5.hacc(e['t']) for e in P['frontier'])
    c = FX['c67']
    t = R5.parse(c['t'])
    assert R5.replay(t, c['paths']) == R5.parse(c['D']) and not R5.hacc(t)
    S = G.Store(); w = S.of_tuple(R5.parse(c['w'])); D = S.of_tuple(R5.parse(c['D']))
    for g in G.GOOD:
        rd = G.Reading(S, g)
        assert not rd.R(w) and rd.R(D)
    assert P['c67'][0]['k'] == 2


def test_all_certificates_pass():
    for key, L in P.items():
        assert collections.Counter(G.check(e['t'], e['k'], e['routes'], None if i % 7 == 0 else [])
                                   for i, e in enumerate(L)) == {'ok': len(L)}, key


def test_negatives_fail():
    for key, L in P.items():
        nk, nt = G.negatives(L, 1)
        assert all(G.check_neg(e['t'], e['k'], e['routes']) == 'fails' for e in nk + nt), key
    assert sum(len(G.negatives(P[n], G.NEG_TOK_STEP)[0]) for n in range(1, 10)) == 1186


def test_checker_is_live():
    e = P['frontier'][7]                                  # k = 10
    assert G.check(e['t'], e['k'] - 1, e['routes'], []) != 'ok'
    r = dict(e['routes']); r[22] = r[22] + [('s1',)]
    assert G.check(e['t'], e['k'], r, []) != 'ok'
    # a filler outside ClsFH0 σ (S, state 0) breaks some route on the filling
    hit = sum(1 for x in P[9][:400] if x['k'] > 0 and G.check(x['t'], x['k'], x['routes'], ['S']) == 'fill_mismatch@22')
    assert hit > 0


def test_development_agrees():
    # the DAG development (search side) and the tuple development (checker side) agree
    for e in P[9][::50] + P['frontier']:
        S = G.Store(); u = S.of_tuple(e['t'])
        for _ in range(e['k']): u = S.dev(u, {})
        assert S.to_tuple(u) == G.gk_t(e['t'], e['k'])


def test_lean_files_match_emitter():
    out = G.build(P)
    assert len(out) == 10
    for path, text in out.items():
        assert os.path.exists(path), path
        assert open(path).read() == text, path
    assert sum(len(t.encode()) for t in out.values()) < 15_000_000
