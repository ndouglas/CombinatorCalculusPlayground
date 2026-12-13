# Stage 507: the two twin schemas of R56 -- the Python twin of CombinatorCalculusPlayground/Universality/TwinSchemas.lean.
#   Theta(X, Y)   = S (S (S S) Y) (S X Y)  /  S (S Y (S X Y)) (S (S S X) Y)
#                   common reduct  Y a (X a (Y a)) (a (Y a) (X a (Y a)))
#   Omega_k(X, Y) = S (S (S^k (S (S S))) Y) (S (S^k (S X)) Y)  /  S (S (S^k (S S (S X))) Y) (S (S^k (S (S S X))) Y)
#                   (S^k = k-fold S-wrap) common reduct OmN(X, p_k, q_k), OmN(X, p, q) = p q (X q (p q)) (q (p q) (X q (p q)))
#                   with (p_0, q_0) = (a, Y a), (p_{k+1}, q_{k+1}) = (q_k, p_k q_k).
# Core C_{A,B}(p, q) = A p q (B p q).  Core lemma: S (S A Y) (S B Y) a ->* C_{A,B}(a, Y a); S-wrap step:
# C_{S A, S B}(p, q) ->* C_{A,B}(q, p q); Omega core identity: C_{S (S S), S X}(p, q) and C_{S S (S X), S (S S X)}(p, q)
# both ->* OmN(X, p, q).  All checked symbolically (every parameter a free atom; reduction is closed under substitution).
# T(X) = Theta(X, S), V(X) = Theta(X, S S), U(X) = Omega_0(X, S); pair A = Omega_0(S, S S), pair B = Omega_1(S, S).
# `chains()` lists the generic contraction paths that TwinSchemas.lean replays (`lean NAME` prints one as `refine` lines).
# CLI:  python3 probes/stage507_twinschemas.py check       (symbolic laws, k <= 4, and concrete members, parameters <= 3 leaves)
#       python3 probes/stage507_twinschemas.py lean NAME   (the Lean `refine` chain of one chain lemma)
import sys
from stage442_twins import P, app, nf, show
from stage505_twinfam import lean_chain, normal_params

def subst(t, env):
    """Simultaneous substitution of atoms by terms."""
    if isinstance(t, tuple): return app(subst(t[1], env), subst(t[2], env))
    return env.get(t, t)

def swrap(k, t):
    for _ in range(k): t = app('S', t)
    return t

def core(a, b, p, q):
    """C_{A,B}(p, q) = A p q (B p q)."""
    return app(app(app(a, p), q), app(app(b, p), q))

def wpair(k, p, q):
    """(p_k, q_k): k iterations of (p, q) -> (q, p q)."""
    for _ in range(k): p, q = q, app(p, q)
    return p, q

def theta(x, y):
    return (subst(P('S (S (S S) Y) (S X Y)'), {'X': x, 'Y': y}),
            subst(P('S (S Y (S X Y)) (S (S S X) Y)'), {'X': x, 'Y': y}))

def theta_nf(x, y, a):
    return subst(P('Y a (X a (Y a)) (a (Y a) (X a (Y a)))'), {'X': x, 'Y': y, 'a': a})

def omega_core(x):
    """((A1, B1), (A2, B2)) of Omega's core."""
    return ((P('S (S S)'), app('S', x)), (app(P('S S'), app('S', x)), app('S', app(P('S S'), x))))

def omega_core_nf(x, p, q):
    return subst(P('p q (X q (p q)) (q (p q) (X q (p q)))'), {'X': x, 'p': p, 'q': q})

def omega(k, x, y):
    return tuple(app(app('S', app(app('S', swrap(k, a)), y)), app(app('S', swrap(k, b)), y)) for a, b in omega_core(x))

def omega_nf(k, x, y, a):
    return omega_core_nf(x, *wpair(k, a, app(y, a)))

def _theta_chain(side):
    return (lambda x, y: app(theta(x, y)[side], 'v'), lambda x, y: theta_nf(x, y, 'v'))

def _core_chain(side):
    # parameters: X := x, p := y (q stays free)
    return (lambda x, y: core(*omega_core(x)[side], y, 'q'), lambda x, y: omega_core_nf(x, y, 'q'))

def chains():
    """(Lean theorem name, symbolic start term, instance(x, y), target(x, y)) for every replayed chain."""
    out = []
    for side, name in ((0, 'Θ₁_app'), (1, 'Θ₂_app')):
        inst, tgt = _theta_chain(side)
        out.append((name, inst('X', 'Y'), inst, tgt))
    for side, name in ((0, 'Ωcore₁_red'), (1, 'Ωcore₂_red')):
        inst, tgt = _core_chain(side)
        out.append((name, inst('X', 'p'), inst, tgt))
    # core lemma (A := x, B := y) and S-wrap step (A := x, B := y)
    out.append(('core_app', P('S (S A Y) (S B Y) v'),
                lambda x, y: subst(P('S (S A Y) (S B Y) v'), {'A': x, 'B': y}),
                lambda x, y: core(x, y, 'v', P('Y v'))))
    out.append(('core_wrap', core(app('S', 'A'), app('S', 'B'), 'p', 'q'),
                lambda x, y: core(app('S', x), app('S', y), 'p', 'q'),
                lambda x, y: core(x, y, 'q', P('p q'))))
    return out

CHAIN_LENGTHS = {'Θ₁_app': 6, 'Θ₂_app': 6, 'Ωcore₁_red': 5, 'Ωcore₂_red': 6, 'core_app': 3, 'core_wrap': 2}

USAGE = 'usage: stage507_twinschemas.py check | lean NAME'

def main(argv):
    if argv[:1] == ['check'] and len(argv) == 1:
        a, b = (nf(app(t, 'v')) for t in theta('X', 'Y'))
        print('Theta  nf', show(a), a == b == theta_nf('X', 'Y', 'v'))
        for k in range(5):
            a, b = (nf(app(t, 'v')) for t in omega(k, 'X', 'Y'))
            print('Omega_%d' % k, a == b == omega_nf(k, 'X', 'Y', 'v'))
        ps = normal_params(3)
        ok = all(len({nf(app(t, 'v')) for t in pr}) == 1 for x in ps for y in ps
                 for pr in [theta(x, y)] + [omega(k, x, y) for k in range(3)])
        print('concrete members (params <= 3 leaves, k <= 2) join:', ok)
        return 0
    names = {n: s for n, s, _, _ in chains()}
    if argv[:1] == ['lean'] and len(argv) == 2 and argv[1] in names:
        print('\n'.join('  ' + l for l in lean_chain(names[argv[1]])))
        return 0
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
