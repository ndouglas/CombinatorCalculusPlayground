# Stage 521 tests: the pinned head-hole certificates of R63 §2.2 (TwinHeadHoleCerts*.lean) and the elimination rows.
# Data: the committed fixture probes/stage521_headhole_fixture.json (184 placements, 834 certificates; provenance in
# the file). Checked here: the fixture's counts; every certificate passes the emitter's own heterogeneous checker
# (replay, two-constant reading, final constant, extraction on sample ClsFH0 fillings); coverage (one certificate per
# placement and certified map in {23,24,25}^2); the negative controls fail; mutants never pass the reading and then
# fail on a filling; the elimination rows (applied-only hole in C, or in the R0 normal form reached by recorded
# paths); the Lean files on disk are exactly what the emitter writes.
import collections, os
import stage521_headhole as H

FX = H.load_fixture()


def test_fixture_counts():
    P, C = FX
    assert len(P) == 184 and len(C) == 834
    assert collections.Counter(r['src'] for r in P) == {'C': 172, 'NF': 12}
    assert collections.Counter(len(r['ok']) for r in P) == {3: 124, 9: 34, 6: 26}


def test_designated_hole_is_applied_only_and_23_certified():
    # R63 §2.2: the certified-map sets are {(σ₀, σ₁) : σ_j ∈ A} with j the applied-only hole, and 23 ∈ A always
    for r in FX[0]:
        sj = {m[r['j']] for m in r['ok']}
        assert 23 in sj
        assert set(map(tuple, r['ok'])) == {m for m in H.MAPS if m[r['j']] in sj}


def test_all_certificates_pass():
    bad = [(c['p'], c['map'], res) for c in FX[1] for res in [H.check(c, FX[0])] if res != 'ok']
    assert bad == []


def test_coverage():
    P, C = FX
    got = collections.Counter((c['p'], tuple(c['map'])) for c in C)
    want = {(p, tuple(m)) for p, r in enumerate(P) for m in r['ok']}
    assert set(got) == want and max(got.values()) == 1
    assert all(c['fin'] == P[c['p']]['i'] for c in C)
    assert all(r['i'] == 1 - r['j'] for r in P)


def test_negative_controls():
    negs = H.negatives(FX)
    assert len(negs['map']) == 822 and len(negs['fin']) == 834
    assert all(H.check(c, FX[0]) != 'ok' for c in negs['map'] + negs['fin'])
    # neg_map changes only the applied-hole state (review n5): the source map is certified and differs only at j
    for c in negs['map']:
        j = FX[0][c['p']]['j']
        assert c['src'] in FX[0][c['p']]['ok'] and c['src'][1 - j] == c['map'][1 - j] and c['src'][j] == 23


def test_fill_comparison_is_live():
    # a filler outside ClsFH0 (here S, state 0) at the final constant's partner breaks some na-routes
    hit = sum(1 for c in FX[1] if H.check(c, FX[0], taus=[('S', 'S')]) == 'fill_mismatch')
    assert hit > 0


SWAP = {'s1': 's2', 's2': 's1', 'nf': 'na', 'na': 'nf', 'sc': 's2'}


def mutants(c):
    beta, steps = c['beta'], c['steps']
    for i, k in enumerate(beta):
        if k[0] == 'node':
            for j in (k[1] - 1, k[1] + 1):
                yield dict(c, beta=beta[:i] + [('node', j)] + beta[i + 1:])
        else:
            yield dict(c, beta=beta[:i] + [(SWAP[k[0]],)] + beta[i + 1:])
    if beta: yield dict(c, beta=beta[:-1])
    if steps: yield dict(c, steps=steps[:-1])


def test_mutants_never_fill_mismatch():
    # Lemma C^H (TwinRouteH.tokH_fill): a route accepted by the heterogeneous reading never fails on a ClsH filling
    res = collections.Counter()
    for c in FX[1][::7]:
        for m in mutants(c):
            r = H.check(m, FX[0])
            assert r != 'fill_mismatch'
            res[r == 'ok'] += 1
    assert res[False] > 0


def test_elimination_rows():
    rows = H.elim_rows(FX[0])
    assert len(rows) == 184
    assert sum(1 for r in rows if r['ps']) == 12
    for r in rows:
        N = H.replay(r['t'], r['ps'])
        assert N is not None and H.min_args(N, 'y%d' % r['j']) >= 1


def test_lean_files_match_emitter():
    for path, text in H.files(FX).items():
        assert os.path.exists(path), path
        assert open(path).read() == text, path
