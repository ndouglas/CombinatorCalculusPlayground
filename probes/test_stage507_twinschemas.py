# Stage 507 tests: the two twin schemas Theta(X, Y) and Omega_k(X, Y) of R56 (Lean: Universality/TwinSchemas.lean).
# Symbolic checks (X, Y, the argument v and the core variables p, q all free atoms): the Theta law, the Omega core
# identity, the core lemma and the S-wrap step, and Omega_k for k <= 4 against the closed form OmN(X, p_k, q_k).
# Instances: T, U, V of Stage 505, P1-P4, pair A and pair B. The symbolic contraction paths are replayed on small
# concrete parameters (genericity evidence), and the Lean `refine` chains are checked against the emitter (drift test).
import os, re
import stage442_twins as T
import stage505_twinfam as F5
import stage507_twinschemas as W

X, Y = 'X', 'Y'

def test_theta_symbolic_law():
    a, b = (T.nf(T.app(t, 'v')) for t in W.theta(X, Y))
    assert a == b == T.P('Y v (X v (Y v)) (v (Y v) (X v (Y v)))')

def test_theta_nf_closed_form():
    assert W.theta_nf(X, Y, 'v') == T.P('Y v (X v (Y v)) (v (Y v) (X v (Y v)))')

def test_core_lemma_symbolic():
    # S (S A Y) (S B Y) a ->* C_{A,B}(a, Y a), A, B, Y, a free
    t = T.P('S (S A Y) (S B Y) v')
    assert T.nf(t) == W.core('A', 'B', 'v', T.P('Y v'))

def test_swrap_step_symbolic():
    # C_{S A, S B}(p, q) ->* C_{A,B}(q, p q)
    assert T.nf(W.core(T.app('S', 'A'), T.app('S', 'B'), 'p', 'q')) == W.core('A', 'B', 'q', T.P('p q'))

def test_omega_core_identity():
    (a1, b1), (a2, b2) = W.omega_core(X)
    n1 = T.nf(W.core(a1, b1, 'p', 'q')); n2 = T.nf(W.core(a2, b2, 'p', 'q'))
    assert n1 == n2 == W.omega_core_nf(X, 'p', 'q') == T.P('p q (X q (p q)) (q (p q) (X q (p q)))')

def test_wpair():
    assert W.wpair(0, 'p', 'q') == ('p', 'q')
    assert W.wpair(1, 'p', 'q') == ('q', T.P('p q'))
    assert W.wpair(2, 'p', 'q') == (T.P('p q'), T.P('q (p q)'))

def test_omega_k_symbolic_upto_4():
    for k in range(5):
        a, b = (T.nf(T.app(t, 'v')) for t in W.omega(k, X, Y))
        assert a == b == W.omega_nf(k, X, Y, 'v'), k

def test_swrap():
    assert W.swrap(0, 'A') == 'A'
    assert W.swrap(2, 'A') == T.P('S (S A)')

def test_instances_T_U_V():
    for x in ('S', T.P('S S'), X):
        assert F5.instance('T', x) == W.theta(x, 'S')
        assert F5.instance('V', x) == W.theta(x, T.P('S S'))
        assert F5.instance('U', x) == W.omega(0, x, 'S')

def test_instances_pairs_A_B():
    assert W.omega(0, 'S', T.P('S S')) == (T.P('S (S (S (S S)) (S S)) (S (S S) (S S))'),
                                           T.P('S (S (S S (S S)) (S S)) (S (S (S S S)) (S S))'))
    assert W.omega(1, 'S', 'S') == (T.P('S (S (S (S (S S))) S) (S (S (S S)) S)'),
                                     T.P('S (S (S (S S (S S))) S) (S (S (S (S S S))) S)'))
    assert W.omega(2, 'S', 'S')[0] == T.P('S (S (S (S (S (S S)))) S) (S (S (S (S S))) S)')

def test_members_normal_and_distinct():
    ps = F5.normal_params(3)
    for x in ps:
        for y in ps:
            for pair in [W.theta(x, y)] + [W.omega(k, x, y) for k in range(3)]:
                assert pair[0] != pair[1]
                assert all(T.step(t) is None for t in pair)

def test_concrete_members_join():
    ps = F5.normal_params(3)
    for x in ps:
        for y in ps:
            for pair in [W.theta(x, y)] + [W.omega(k, x, y) for k in range(3)]:
                a, b = (T.nf(T.app(t, 'v')) for t in pair)
                assert a is not None and a == b, tuple(T.show(t) for t in pair)

def test_chains_are_generic():
    ps = F5.normal_params(3)
    for name, sym, inst, target in W.chains():
        paths = F5.lo_paths(sym)
        for x in ps:
            for y in ps:
                assert F5.replay(inst(x, y), paths) == target(x, y), (name, T.show(x), T.show(y))

def test_chain_lengths():
    assert {name: len(F5.lo_paths(sym)) for name, sym, _, _ in W.chains()} == W.CHAIN_LENGTHS

LEAN = os.path.join(os.path.dirname(__file__), '..', 'CombinatorCalculusPlayground', 'Universality', 'TwinSchemas.lean')

def test_lean_chains_match_emitter():
    src = open(LEAN).read()
    for name, sym, _, _ in W.chains():
        m = re.search(r'theorem %s .*?:= by\n(.*?exact Steps\.refl _)' % re.escape(name), src, re.S)
        assert m, name
        got = [l.strip() for l in m.group(1).splitlines()]
        assert got == F5.lean_chain(sym), name

def test_instances_P1_to_P4():
    assert W.theta('S', 'S') == (T.P('S (S (S S) S) (S S S)'), T.P('S (S S (S S S)) (S (S S S) S)'))
    assert W.theta(T.P('S S'), 'S') == (T.P('S (S (S S) S) (S (S S) S)'), T.P('S (S S (S (S S) S)) (S (S S (S S)) S)'))
    assert W.theta('S', T.P('S S')) == (T.P('S (S (S S) (S S)) (S S (S S))'),
                                        T.P('S (S (S S) (S S (S S))) (S (S S S) (S S))'))
    assert W.omega(0, 'S', 'S') == (T.P('S (S (S (S S)) S) (S (S S) S)'), T.P('S (S (S S (S S)) S) (S (S (S S S)) S)'))

def test_cli_check(capsys):
    assert W.main(['check']) == 0
    out = capsys.readouterr().out
    assert 'True' in out and 'False' not in out

def test_cli_lean_chain(capsys):
    assert W.main(['lean', 'core_wrap']) == 0
    got = [l.strip() for l in capsys.readouterr().out.splitlines()]
    assert got == F5.lean_chain(W.core(T.app('S', 'A'), T.app('S', 'B'), 'p', 'q'))

def test_cli_without_args_prints_usage(capsys):
    assert W.main([]) == 2
    assert 'usage' in capsys.readouterr().err
