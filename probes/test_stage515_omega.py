# Stage 515 tests: R60 §2 on small terms (the Python twin of TwinOmega.lean).
# Lemma Ω (bf(N(τ x)) = ω(τ)) on every normal τ <= 9 leaves (all normalise); ω-EQ / C60 / Lemma U′ on the R56 twin pairs
# <= 11 leaves (one pair) and on κ (R57's 14 / 18-leaf pair). Mutation tests: a wrong ω fails Lemma Ω, and the C60 /
# Lemma U′ detectors fire on synthetic inputs. C58 (TwinTowers.lean): no mixed-height tower twin, (M) and Lemma T on
# b <= 6 leaves, heights <= 5; a fake tower makes the C58 detector fire.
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
    # C58 / (M) / Lemma T on normal b <= 6 leaves, heights <= 5
    stats, fails = O.towers(6, 5)
    assert fails == [] and stats['b'] == 38 and stats['capped'] == 0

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
