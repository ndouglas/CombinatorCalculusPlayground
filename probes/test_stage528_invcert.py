# Stage 528 tests: tree-automaton invariant certificates pinned in TwinInvariantCerts*.lean. Data: the committed
# fixture probes/stage528_invcert_fixture.json (Stage 527's certificates, provenance inside). Checked here: the three
# certificates pass (M), (C), (N) with the Lean-literal values (163 / 2,931 / 4,614 redex matches, R67 §1.3); the value
# abstraction's R flag equals the exact route search of Stage 525 on random terms (so "route ⇒ R flag" is not vacuous);
# t₁'s Gross–Knuth iterates are accepted at the root and have no route; the checks are live (dropped transitions,
# a term with a route, a root with R); t₁, t₂, t₃ are H-rejected one-Y terms with 14 leaves and mval 5; the Lean files on
# disk are exactly what the emitter writes.
import random
import stage517_routecert as R5
import stage525_gkcerts as G
import stage528_invcert as I

FX = I.load_fixture()
C = FX['certs']


def test_provenance():
    assert 'stage527' in FX['provenance'] and 'reviewer' in FX['provenance']


def test_certificates_pass():
    expect = {'t1': (49, 159, 163), 't2': (450, 2332, 2931), 't3': (706, 3591, 4614)}
    for nm, (ns, nt, nm_) in expect.items():
        c = C[nm]
        assert (c['nstates'], len(c['trans'])) == (ns, nt)
        r = I.check_cert(c)
        assert r['ok'] and r['matches'] == nm_ and r['closure_failures'] == 0, nm


def test_terms_are_c61_counterexample_candidates():
    for nm in ('t1', 't2', 't3'):
        t = R5.parse(C[nm]['term'])
        assert R5.size(t) == 14 and not R5.hacc(t) and R5.mval(t) == 5
        assert R5.show(t).count('y') == 1


def _gen(rnd, n):
    if n == 1: return 'S' if rnd.random() < 0.75 else 'y'
    k = rnd.randint(1, n - 1)
    return (_gen(rnd, k), _gen(rnd, n - k))


def test_value_R_is_the_exact_route_flag():
    rnd = random.Random(528)
    S = G.Store(); n = 0
    for _ in range(1500):
        t = _gen(rnd, rnd.randint(1, 24)); u = S.of_tuple(t)
        for sg in I.GOOD:
            assert I.valOf(t, sg)[3] == G.Reading(S, sg).R(u), (R5.show(t), sg)
            n += 1
    assert n == 1500 * 9


def test_value_components_match_reading():
    rnd = random.Random(5281)
    S = G.Store()
    for _ in range(500):
        t = _gen(rnd, rnd.randint(1, 18)); u = S.of_tuple(t)
        for sg in I.GOOD:
            rd = G.Reading(S, sg); v = I.valOf(t, sg)
            assert v[0] == rd.st(u) and v[1] == S.yspine(u) and v[2] == rd.anchored(u)


def test_gk_iterates_accepted_without_route():
    c = C['t1']; out = I.index(c['trans'])
    S = G.Store(); u = S.of_tuple(R5.parse(c['term'])); m = {}
    for k in range(6):
        t = S.to_tuple(u)
        assert c['root'] in I.run_states(out, t), k
        for sg in I.GOOD:
            assert not G.Reading(S, sg).R(u)
        u = S.dev(u, m)


def test_checks_are_live():
    c = C['t1']
    mneg, cneg, rst = I.negatives(c)
    tr = [tuple(e) for e in c['trans']]
    t = R5.parse(c['term'])
    assert c['root'] not in I.run_states(I.index([e for e in tr if e != mneg]), t)
    assert I.closure([e for e in tr if e != cneg])[1]
    V = I.values(c['trans'], c['nstates'], 22)
    assert any(v[3] for v in V[rst])
    assert c['root'] not in I.run_states(I.index(tr), R5.parse('S S S (S y) (S S S S)'))
    caught = sum(1 for e in tr if not I.check_cert(dict(c, trans=[x for x in tr if x != e]))['ok'])
    assert caught == 156                                   # R67 review: 156 / 159 deletions caught, 3 redundant


def test_lean_files_match_emitter():
    for path, text in I.build(FX).items():
        assert open(path).read() == text, path


def test_separation_routes():
    assert len(FX['sep']) == 8 and 'sepcert' in FX['sep_provenance']
    for e in FX['sep']:
        r = I.check_sep(FX, e)
        assert r['ok'] and r['neg_tok'], e
    # R67 §4.2: rounds 4 / 5 / 4 / 5 for P1–P4 at the side-2 elimination, for t1 and t2
    assert [e['k'] for e in FX['sep']] == [4, 5, 4, 5] * 2


def test_separation_checker_is_live():
    e = FX['sep'][0]
    C0, L, nap, nrest, x2, sg = I.sep_data(FX, e)
    v = I.subst2(x2, L)
    assert not I.gk_route_ok(v, e['k'] - 1, sg, e['beta'])          # one round too early
    # with the final and the inert occurrence exchanged, the route does not end in c 0
    sw = I.subst2(x2, I.put(I.put(L, (0, 1, 0, 1, 1), 1), (1, 1, 0, 1, 1), 0))
    assert not I.gk_route_ok(sw, e['k'], sg, e['beta'])
