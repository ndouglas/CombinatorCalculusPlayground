# Stage 515 tests: R60 §2 on small terms (the Python twin of TwinOmega.lean).
# Lemma Ω (bf(N(τ x)) = ω(τ)) on every normal τ <= 9 leaves (all normalise); ω-EQ / C60 / Lemma U′ on the R56 twin pairs
# <= 11 leaves (one pair) and on κ (R57's 14 / 18-leaf pair). Mutation tests: a wrong ω fails Lemma Ω, and the C60 /
# Lemma U′ detectors fire on synthetic inputs; four census twin pairs with ω = S, S S, S (S S) (review m4). C58
# (TwinTowers.lean): (M), Lemma T and no mixed-height twin on b <= 6 leaves plus the census twin b-pairs (24 real
# equal-height twin buckets, review m3), heights <= 5; R60's α-space check (19,512 pairs (c_k, c_{k+1}), no
# coincidence); a fake tower makes the C58 detector fire.
import os
import stage515_omega as O

S = 'S'
app = O.app

def P(*xs):
    t = xs[0]
    for x in xs[1:]: t = app(t, x)
    return t

# R57's κ: κ₁ = S (S (S S) (S (S S) S)) (S (S S (S S)) S), κ₂ = S (S (S (S S) S) (S (S S (S S)) S)) (S (S (S S S)) S)
K1 = P(S, P(S, P(S, S), P(S, P(S, S), S)), P(S, P(S, S, P(S, S)), S))
K2 = P(S, P(S, P(S, P(S, S), S), P(S, P(S, S, P(S, S)), S)), P(S, P(S, P(S, S, S)), S))

def test_normal_counts():
    assert [len(O.normal_terms(n)) for n in range(1, 6)] == [1, 1, 2, 4, 9]

def test_lemma_omega_small():
    stats, fails = O.check(9)
    assert fails == [] and stats['terms'] == stats['normalised'] == 539

def test_twins_le_11():
    stats, fails = O.check(11)
    assert fails == [] and stats['pairs'] == 1

def test_wrong_omega_fails():
    _, fails = O.check(5, omega=O.omega_bad)
    assert any(f[0] == 'omega' for f in fails)

def test_kappa():
    assert O.leaves(K1) == 14 and O.leaves(K2) == 18
    w1, w2 = O.normalize(app(K1, 'x')), O.normalize(app(K2, 'x'))
    assert w1 is not None and w1 == w2
    assert O.bf(w1) == O.omega(K1) == O.omega(K2) == S
    assert K1 not in O.rspine(K2) and K2 not in O.rspine(K1)

def test_omega_examples():
    # ω(S a (S b c)) = ω(c); ω stops at an S R node and at the leaf S
    assert O.omega(P(S, S, P(S, P(S, S), P(S, S)))) == P(S, S)
    assert O.omega(P(S, S, P(S, P(S, S)))) == P(S, P(S, S))
    assert O.omega(P(S, S, P(S, S, S))) == S

def test_bf_of_spine():
    assert O.bf(app(P(S, S), app(P(S, S, S), 'x'))) == P(S, S, S)

def test_rspine_detects_suffix():
    t = P(S, S, P(S, S, S))
    assert P(S, S, S) in O.rspine(t) and P(S, S) not in O.rspine(t)

def test_lemma_u_shape():
    assert O.is_su(P(S, S)) and not O.is_su(P(S, S, S)) and O.is_sab(P(S, S, S))
    # S u x is normal, S a b x is not
    assert O.step(app(P(S, S), 'x')) is None and O.step(app(P(S, S, S), 'x')) is not None

def test_towers_no_mixed_twin():
    # C58 / (M) / Lemma T on normal b <= 6 leaves plus the census twin pairs' sides (review m3), heights <= 5: the
    # twin b-pairs give real equal-height tower twins (5 buckets per pair), so the C58 detector sees twin buckets
    extra = [O.parse(b) for pr in O.TWIN_PAIRS for b in pr]
    stats, fails = O.towers(6, 5, extra=extra)
    assert fails == [] and stats['b'] == 38 + 8 and stats['capped'] == 0
    assert stats['twins'] == 6 * len(O.TWIN_PAIRS)

def test_towers_alone_have_no_twins():
    # without the census pairs the range b <= 6 has no twin bucket at all (why the extra pairs are needed)
    assert O.towers(6, 5)[0]['twins'] == 0

def test_alpha_space_no_coincidence():
    # R60 §1.3 check: (c_k, c_{k+1}), k < 8, over all normal x-containing α <= 6 leaves never coincide across (α, k)
    count, bad = O.alpha_space(6, 8)
    assert count == 19512 and bad == []

def test_twin_pairs_omega():
    # review m4: census twin pairs with ω = S, S S, S (S S): common N(τ x), bf = ω on both sides, ω-EQ, C60, Lemma U′
    omegas = set()
    for a, b in O.TWIN_PAIRS:
        t1, t2 = O.parse(a), O.parse(b)
        w1, w2 = O.normalize(app(t1, 'x')), O.normalize(app(t2, 'x'))
        assert w1 is not None and w1 == w2
        assert O.bf(w1) == O.omega(t1) == O.omega(t2)
        assert t1 not in O.rspine(t2) and t2 not in O.rspine(t1)
        assert not ((O.is_su(t1) and O.is_sab(t2)) or (O.is_su(t2) and O.is_sab(t1)))
        omegas.add(O.show(O.omega(t1)))
    assert omegas == {'S', 'S S', 'S (S S)'}

def test_parse_roundtrip():
    for a, b in O.TWIN_PAIRS:
        assert O.show(O.parse(a)) == a and O.show(O.parse(b)) == b

def test_towers_detector(monkeypatch):
    # a fake tower (every height the same term) must produce mixed-height buckets
    monkeypatch.setattr(O, 'tower', lambda m: S)
    _, fails = O.towers(3, 2)
    assert any(f[0] == 'C58' for f in fails)

def test_pseq():
    ps = O.pseq(S, 3)
    assert ps[0] == 'x' and ps[1] == app(S, 'x') and ps[3] == app(ps[1], ps[2])

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground', 'Universality',
                    'TwinOmega.lean')

LEAN_T = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground', 'Universality',
                      'TwinTowers.lean')

def test_lean_towers_no_drift():
    src = open(LEAN_T).read()
    for name in ['theorem lemmaD ', 'theorem lemmaD_twin', 'theorem C58', 'theorem tower_mixed_not_nfTwin1',
                 'theorem mono_lt', 'theorem lift_steps']:
        assert name in src

def test_lean_no_drift():
    src = open(LEAN).read()
    for name in ['theorem lemmaOmega', 'theorem omega_eq', 'theorem not_rsub', "theorem lemmaU'",
                 'theorem rhSuf_of_nfTwin1', 'theorem not_joinable_of_inPStarA_nfTwin1']:
        assert name in src
    assert '| .app (.app .S _) b => omega b' in src

def test_cli(capsys):
    assert O.main(['check', '7']) == 0
    assert 'OK' in capsys.readouterr().out
    assert O.main(['bogus']) == 2
