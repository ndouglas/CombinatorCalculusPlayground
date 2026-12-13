# Stage 509 tests: the C55 counterexample kappa = K(S) and the family K(V) (Lean: Universality/TwinKappa.lean).
# Symbolic checks (V, X, Y1, Y2, Z and the arguments a, v1, v2, v3 free atoms): the Theta-hat law and its side identity,
# K(V) = Theta-hat(S S (S V), S (S V) S, S, S (S S V)), Theta = Theta-hat(X, Y, Y, S S X), the common reduct KN(V, a);
# kappa = K(S) literally; the "same Y in both positions" shape argument (K(V) matches no Theta / Omega_k side); the
# sub-pair certificate behind irreducibility (positions 1, 10, 101, 1010 of the right root child); the chain emitter and
# the drift test against TwinKappa.lean; CLI usage on bad arguments.
import os, re
import stage442_twins as T
import stage505_twinfam as F5
import stage507_twinschemas as W
import stage509_kappa as K

P = T.P
KN = 'V (S a) (a (S a)) (a (S a) (V (S a) (a (S a)))) (a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a)))))'
KS = 'a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a))))'

def test_theta_hat_reducts_symbolic():
    t1, t2 = K.theta_hat('X', 'Y1', 'Y2', 'Z')
    r1, r2 = K.theta_hat_reducts('X', 'Y1', 'Y2', 'Z', 'a')
    assert T.nf(T.app(t1, 'a')) == r1 == P('Y1 a (X a (Y2 a)) (a (Y1 a) (X a (Y2 a)))')
    assert T.nf(T.app(t2, 'a')) == r2 == P('Y1 a (X a (Y2 a)) (Z a (Y2 a))')

def test_theta_is_theta_hat():
    assert W.theta('X', 'Y') == K.theta_hat('X', 'Y', 'Y', P('S S X'))
    assert T.nf(P('S S X a (Y a)')) == P('a (Y a) (X a (Y a))')

def test_K_is_theta_hat():
    assert K.kfam('V') == K.theta_hat(*K.k_params('V'))

def test_K_side_identity_symbolic():
    x, y1, y2, z = K.k_params('V')
    lhs, rhs = K.side_identity(x, y1, y2, z, 'a')
    assert T.nf(lhs) == T.nf(rhs) == P(KS)

def test_K_common_reduct_symbolic():
    a, b = (T.nf(T.app(t, 'a')) for t in K.kfam('V'))
    assert a == b == K.kn('V', 'a') == P(KN)

def test_kappa_is_K_of_S():
    assert K.KAPPA == (P('S (S (S S) (S (S S) S)) (S (S S (S S)) S)'),
                       P('S (S (S (S S) S) (S (S S (S S)) S)) (S (S (S S S)) S)'))
    assert K.kfam('S') == K.KAPPA
    assert tuple(T.leaves(t) for t in K.KAPPA) == (14, 18)

def test_kappa_joins_and_is_normal_distinct():
    k1, k2 = K.KAPPA
    assert k1 != k2 and T.step(k1) is None and T.step(k2) is None
    assert T.nf(T.app(k1, 'a')) == T.nf(T.app(k2, 'a')) is not None

def test_kappa_normal_form_50_leaves():
    a, b = (T.nf(T.app(t, 'a')) for t in K.KAPPA)
    assert a == b == P(K.KAPPA_NF) and T.leaves(a) == 50 and T.step(a) is None

def test_Sw_family_normal_form():
    for j in range(5):
        v = K.sw(j + 2)
        assert T.step(v) is None
        w = K.wn(j, 'a')
        assert T.nf(T.app(T.app(v, T.P('S a')), T.P('a (S a)'))) == w
        n = K.knw(w, 'a')
        assert T.step(n) is None
        assert T.nf(T.app(K.kfam(v)[0], 'a')) == T.nf(T.app(K.kfam(v)[1], 'a')) == n
        assert K.knw(T.P('V (S a) (a (S a))'), 'a') == K.kn('V', 'a')

def test_K_concrete_members_normal_distinct_join():
    for v in F5.normal_params(3):
        k1, k2 = K.kfam(v)
        assert k1 != k2 and T.step(k1) is None and T.step(k2) is None
        assert T.nf(T.app(k1, 'a')) == T.nf(T.app(k2, 'a')) is not None

def test_schema_matcher_recognises_members():
    for x in ('S', P('S S'), 'X'):
        for y in ('S', P('S S'), 'Y'):
            t1, t2 = W.theta(x, y)
            assert ('Θ₁' in K.schema_sides(t1)) and ('Θ₂' in K.schema_sides(t2))
            for k in range(3):
                o1, o2 = W.omega(k, x, y)
                assert 'Ω₁' in K.schema_sides(o1) and 'Ω₂' in K.schema_sides(o2)

def test_K_not_in_schemas_shape():
    for v in ['V'] + F5.normal_params(3):
        for t in K.kfam(v):
            assert K.schema_sides(t) == set(), T.show(t)

def test_same_Y_shape_fails():
    k1, k2 = K.kfam('V')
    assert K.right_ys(k1) == (P('S (S V) S'), 'S')
    assert K.right_ys(k2) == (P('S (S S (S V)) S'), 'S')

def test_subpairs_positions():
    sp = K.subpairs('V')
    assert sp['1'] == (P('S (S S (S V)) S'), P('S (S (S S V)) S'))
    assert sp['10'] == (P('S (S S (S V))'), P('S (S (S S V))'))
    assert sp['101'] == (P('S S (S V)'), P('S (S S V)'))
    assert sp['1010'] == (P('S S'), 'S')

def test_head_atom_certificates():
    # positions 10, 101 (arity 2) and 1010 (arity 3): distinct argument atoms at the head
    assert K.head_cert('V') == {'10': ('v2', 'v1'), '101': ('v1', 'v2'), '1010': ('v2', 'v1')}

def test_position1_certificate():
    p, q = K.pos1_first_args('V')
    assert p == P('S v1') and q == P('V (S v1) (v1 (S v1))')
    assert K.contains(q, P('v1 (S v1)')) and not K.contains(p, P('v1 (S v1)'))

def test_certificates_for_concrete_V():
    for v in F5.normal_params(3):
        assert set(K.head_cert(v)) == {'10', '101', '1010'}
        p, q = K.pos1_first_args(v)
        assert p == P('S v1')

def test_chains_are_generic():
    ps = F5.normal_params(2)
    for name, sym, inst, target in K.chains():
        paths = F5.lo_paths(sym)
        for v in ps:
            assert F5.replay(inst(v), paths) == target(v), (name, T.show(v))

def test_chain_lengths():
    assert {name: len(F5.lo_paths(sym)) for name, sym, _, _ in K.chains()} == K.CHAIN_LENGTHS

LEAN = os.path.join(os.path.dirname(__file__), '..', 'CombinatorCalculusPlayground', 'Universality', 'TwinKappa.lean')

def test_lean_chains_match_emitter():
    src = open(LEAN).read()
    for name, sym, _, _ in K.chains():
        # anchored: the theorem header may not run into a following `theorem` (closed and free versions share names)
        m = re.search(r'theorem %s (?:(?!\ntheorem ).)*?:= by\n(.*?exact GT\.Steps\.refl _)' % re.escape(name), src, re.S)
        assert m, name
        got = [l.strip() for l in m.group(1).splitlines()]
        assert got == K.lean_chain(sym), name

def test_lean_kappa_literal():
    src = open(LEAN).read()
    assert '`S (S (S S) (S (S S) S)) (S (S S (S S)) S)`' in src
    assert '`S (S (S (S S) S) (S (S S (S S)) S)) (S (S (S S S)) S)`' in src

def test_cli_check(capsys):
    assert K.main(['check']) == 0
    out = capsys.readouterr().out
    assert 'True' in out and 'False' not in out

def test_cli_lean_chain(capsys):
    assert K.main(['lean', 'Kside₁']) == 0
    got = [l.strip() for l in capsys.readouterr().out.splitlines()]
    assert got == K.lean_chain(P('S (S S V) a (S a)'))

def test_cli_bad_args_print_usage(capsys):
    for argv in ([], ['lean'], ['lean', 'nope'], ['check', 'x'], ['bogus']):
        assert K.main(argv) == 2
        assert 'usage' in capsys.readouterr().err
