# Stage 509: the C55 counterexample kappa = K(S) -- the Python twin of
# CombinatorCalculusPlayground/Universality/TwinKappa.lean.
#   Theta-hat(X, Y1, Y2, Z) = S (S (S S) Y1) (S X Y2)  /  S (S Y1 (S X Y2)) (S Z Y2)
#       tau1 a ->* Y1 a W (a (Y1 a) W),  tau2 a ->* Y1 a W (Z a (Y2 a)),  W = X a (Y2 a)
#       so it is an arity-1 twin law whenever the side identity  Z a (Y2 a) ~ a (Y1 a) (X a (Y2 a))  holds.
#   Theta(X, Y) = Theta-hat(X, Y, Y, S S X)   (side identity: S S X a (Y a) ->2 a (Y a) (X a (Y a))).
#   K(V) = Theta-hat(S S (S V), S (S V) S, S, S (S S V))
#        = S (S (S S) (S (S V) S)) (S (S S (S V)) S)  /  S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S)
#       side identity: both sides ->* KS(V, a) = a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a))));
#       common reduct of K1(V) a, K2(V) a: KN(V, a) (16 / 13 leftmost-outermost contractions, V and a free).
#   kappa = K(S) (14 / 18 leaves), the R57 counterexample to C55.
# Not in the schemas: every Omega_k side and Theta_1 have the shape S (S A Y) (S B Y) with the SAME Y in both positions;
# K1(V) has (S (S V) S, S), K2(V) has (S (S S (S V)) S, S); Theta_2 = S (S Y (S X Y)) (S (S S X) Y) has W = S X Y != Y,
# but its A is its Y (S (S Y _) (S _ Y)); K(V) has A != Y on both sides (Lean `SchemaShape`: W = Y or A = Y).
# Normalising subfamily: V = Sw(j + 2), Sw(0) = S, Sw(j + 1) = S (Sw j) S; nf(K_i(V) a) = KNW(Wn(j, a), a) (Lean
# `Free.Sw_nfTwin1`); for general V the common reduct KN(V, a) need not be normal.
# Irreducibility certificate (sub-pairs of the right root child B, positions as 0 = function, 1 = argument):
#   10, 101 (arity 2), 1010 (arity 3): the two normal forms are headed by DIFFERENT argument atoms (for every V);
#   1 (arity 1): both v1-headed; first arguments S v1 (normal) and V (S v1) (v1 (S v1)), which contains the normal,
#   atom-headed v1 (S v1) -- preserved by every S-step -- while S v1 does not.
# `chains()` lists the contraction paths that TwinKappa.lean replays over `C45.GT` (`lean NAME` prints one).
# CLI:  python3 probes/stage509_kappa.py check       (symbolic laws, shape check, certificates)
#       python3 probes/stage509_kappa.py lean NAME   (the Lean `refine` chain of one chain lemma)
import sys
from stage442_twins import P, app, nf, show, spine
from stage505_twinfam import lo_paths, normal_params
from stage507_twinschemas import subst, swrap

def theta_hat(x, y1, y2, z):
    env = {'X': x, 'Y1': y1, 'Y2': y2, 'Z': z}
    return (subst(P('S (S (S S) Y1) (S X Y2)'), env), subst(P('S (S Y1 (S X Y2)) (S Z Y2)'), env))

def theta_hat_reducts(x, y1, y2, z, a):
    env = {'X': x, 'Y1': y1, 'Y2': y2, 'Z': z, 'a': a}
    return (subst(P('Y1 a (X a (Y2 a)) (a (Y1 a) (X a (Y2 a)))'), env),
            subst(P('Y1 a (X a (Y2 a)) (Z a (Y2 a))'), env))

def side_identity(x, y1, y2, z, a):
    """(Z a (Y2 a), a (Y1 a) (X a (Y2 a)))."""
    env = {'X': x, 'Y1': y1, 'Y2': y2, 'Z': z, 'a': a}
    return subst(P('Z a (Y2 a)'), env), subst(P('a (Y1 a) (X a (Y2 a))'), env)

def k_params(v):
    """(X, Y1, Y2, Z) with K(V) = Theta-hat(X, Y1, Y2, Z)."""
    return tuple(subst(P(s), {'V': v}) for s in ('S S (S V)', 'S (S V) S', 'S', 'S (S S V)'))

def kfam(v):
    return tuple(subst(P(s), {'V': v}) for s in ('S (S (S S) (S (S V) S)) (S (S S (S V)) S)',
                                                 'S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S)'))

def kn(v, a):
    return subst(P('V (S a) (a (S a)) (a (S a) (V (S a) (a (S a)))) (a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a)))))'),
                 {'V': v, 'a': a})

KAPPA = kfam('S')

def sw(j):
    t = 'S'
    for _ in range(j): t = app(app('S', t), 'S')
    return t

def wn(j, a):
    """Normal form of Sw(j + 2) (S a) (a (S a))."""
    t = subst(P('a (S (S a) (S (S a))) (S (S a) (S (S a) (S (S a))))'), {'a': a})
    for _ in range(j): t = app(t, subst(P('S (S a)'), {'a': a}))
    return app(t, subst(P('a (S a)'), {'a': a}))

def knw(w, a):
    """KN(V, a) with W = V (S a) (a (S a)) abstracted: W (a (S a) W) (a W (a (S a) W))."""
    return subst(P('W (a (S a) W) (a W (a (S a) W))'), {'W': w, 'a': a})
# nf(kappa_1 a) = nf(kappa_2 a), a free (50 leaves; R57 §3.2)
KAPPA_NF = ('a (a (S a) (a (S a) (S (S a) (a (S a))))) (a (S a) (S (S a) (a (S a))) (a (S a) (a (S a) (S (S a) (a (S a))))))'
            ' (a (S (S a) (a (S a))) (a (S a) (S (S a) (a (S a)))))')

# ## Schema shape matching (both sides of Theta, both sides of every Omega_k)

def _sab(t):
    """(A, B) if t = S A B, else None."""
    h, args = spine(t)
    return tuple(args) if h == 'S' and len(args) == 2 else None

def right_ys(t):
    """For t = S (S A Y) (S B Y'): (Y, Y'), else None."""
    ab = _sab(t)
    if ab is None: return None
    l, r = _sab(ab[0]), _sab(ab[1])
    return (l[1], r[1]) if l and r else None

def _unwrap(a, b):
    """All (k, A, B) with a = S^k A, b = S^k B."""
    out, k = [(0, a, b)], 0
    while _sa(a) is not None and _sa(b) is not None:
        a, b, k = _sa(a), _sa(b), k + 1
        out.append((k, a, b))
    return out

def _sa(t):
    h, args = spine(t)
    return args[0] if h == 'S' and len(args) == 1 else None

def schema_sides(t):
    """The set of schema sides ('Θ₁', 'Θ₂', 'Ω₁', 'Ω₂') that t is a literal instance of (any X, Y, k)."""
    out = set()
    ab = _sab(t)
    if ab is None: return out
    l, r = _sab(ab[0]), _sab(ab[1])
    if l and r and l[1] == r[1]:
        y = l[1]
        if l[0] == P('S S'): out.add('Θ₁')                            # S (S (S S) Y) (S X Y)
        for _, a, b in _unwrap(l[0], r[0]):
            if a == P('S (S S)') and _sa(b) is not None: out.add('Ω₁')     # S^k (S (S S)) / S^k (S X)
            sa = _sab(a)
            if sa and sa[0] == 'S' and _sa(sa[1]) is not None and b == app('S', app(P('S S'), _sa(sa[1]))):
                out.add('Ω₂')                                               # S^k (S S (S X)) / S^k (S (S S X))
    if l and r:                                                             # Theta_2: S (S Y (S X Y)) (S (S S X) Y)
        y, sxy = l
        sx = _sab(sxy)
        if sx and sx[1] == y and r[1] == y and r[0] == app(P('S S'), sx[0]): out.add('Θ₂')
    return out

# ## Irreducibility certificate (sub-pairs of the right root child)

def subpairs(v):
    """Position -> (side-1 subterm, side-2 subterm) for positions 1, 10, 101, 1010 (0 = function, 1 = argument)."""
    def at(t, pos):
        for ch in pos: t = t[1] if ch == '0' else t[2]
        return t
    k1, k2 = kfam(v)
    return {p: (at(k1, p), at(k2, p)) for p in ('1', '10', '101', '1010')}

ARITY = {'10': 2, '101': 2, '1010': 3}

def _apply_atoms(t, n):
    for i in range(1, n + 1): t = app(t, 'v%d' % i)
    return t

def head_cert(v):
    """Position -> (head atom side 1, head atom side 2) of the arity-k normal forms, when the heads differ."""
    out = {}
    for pos, (x, y) in subpairs(v).items():
        if pos not in ARITY: continue
        hx, hy = (spine(nf(_apply_atoms(t, ARITY[pos])))[0] for t in (x, y))
        if hx != hy and hx.startswith('v') and hy.startswith('v'): out[pos] = (hx, hy)
    return out

def pos1_first_args(v):
    """First arguments of the arity-1 normal forms at position 1 (both v1-headed)."""
    x, y = subpairs(v)['1']
    out = []
    for t in (x, y):
        h, args = spine(nf(_apply_atoms(t, 1)))
        assert h == 'v1'
        out.append(args[0])
    return tuple(out)

def contains(t, o):
    if t == o: return True
    return isinstance(t, tuple) and (contains(t[1], o) or contains(t[2], o))

# ## Chains replayed in TwinKappa.lean

PARAMS = ('X', 'Y', 'Y1', 'Y2', 'Z', 'V')

def _chain(name, s, tgt):
    sym, target = P(s), P(tgt)
    inst = lambda v, t=sym: subst(t, {p: v for p in PARAMS})
    return (name, sym, inst, lambda v, t=target: subst(t, {p: v for p in PARAMS}))

def chains():
    """(Lean theorem name, symbolic start, instance(v), target(v)) for every replayed chain; every parameter := v."""
    ks = 'a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a))))'
    k1, k2 = (show(t) for t in kfam('V'))
    return [
        _chain('Θh₁_app', 'S (S (S S) Y1) (S X Y2) a', 'Y1 a (X a (Y2 a)) (a (Y1 a) (X a (Y2 a)))'),
        _chain('Θh₂_app', 'S (S Y1 (S X Y2)) (S Z Y2) a', 'Y1 a (X a (Y2 a)) (Z a (Y2 a))'),
        _chain('Θside_red', 'S S X a (Y a)', 'a (Y a) (X a (Y a))'),
        _chain('Kside₁', 'S (S S V) a (S a)', ks),
        _chain('Kside₂', 'a (S (S V) S a) (S S (S V) a (S a))', ks),
        _chain('K₁_app', '(%s) a' % k1, show(kn('V', 'a'))),
        _chain('K₂_app', '(%s) a' % k2, show(kn('V', 'a'))),
        _chain('B₁_red', 'S (S S (S V)) S v1', 'v1 (S v1) (V (S v1) (v1 (S v1)))'),
        _chain('B₂_red', 'S (S (S S V)) S v1', 'v1 (V (S v1) (v1 (S v1))) (v1 (S v1) (V (S v1) (v1 (S v1))))'),
        _chain('P10₁_red', 'S (S S (S V)) v1 v2', 'v2 (v1 v2) (V (v1 v2) (v2 (v1 v2)))'),
        _chain('P10₂_red', 'S (S (S S V)) v1 v2', 'v1 v2 (v2 (v1 v2)) (V (v1 v2) (v2 (v1 v2)))'),
        _chain('P101₁_red', 'S S (S V) v1 v2', 'v1 v2 (V v2 (v1 v2))'),
        _chain('P101₂_red', 'S (S S V) v1 v2', 'v2 (v1 v2) (V v2 (v1 v2))'),
        _chain('P1010₁_red', 'S S v1 v2 v3', 'v2 v3 (v1 v2 v3)'),
        _chain('P1010₂_red', 'S v1 v2 v3', 'v1 v3 (v2 v3)'),
        _chain('κ₁_app', '(%s) a' % show(KAPPA[0]), KAPPA_NF),
        _chain('κ₂_app', '(%s) a' % show(KAPPA[1]), KAPPA_NF),
    ]

CHAIN_LENGTHS = {'Θh₁_app': 6, 'Θh₂_app': 4, 'Θside_red': 2, 'Kside₁': 4, 'Kside₂': 5, 'K₁_app': 16, 'K₂_app': 13,
                 'B₁_red': 4, 'B₂_red': 5, 'P10₁_red': 4, 'P10₂_red': 4, 'P101₁_red': 3, 'P101₂_red': 3,
                 'P1010₁_red': 2, 'P1010₂_red': 1, 'κ₁_app': 26, 'κ₂_app': 23}

def lean_step(path):
    s = 'GT.Step.S_red _ _ _'
    for c in reversed(path): s = 'GT.Step.app%s (%s)' % (c, s)
    return s

def lean_chain(t):
    return ['refine GT.Steps.tail (%s) ?_' % lean_step(p) for p in lo_paths(t)] + ['exact GT.Steps.refl _']

USAGE = 'usage: stage509_kappa.py check | lean NAME'

def main(argv):
    if argv[:1] == ['check'] and len(argv) == 1:
        t1, t2 = theta_hat('X', 'Y1', 'Y2', 'Z')
        print('Theta-hat reducts', (nf(app(t1, 'a')), nf(app(t2, 'a'))) == theta_hat_reducts('X', 'Y1', 'Y2', 'Z', 'a'))
        print('K(V) = Theta-hat(...)', kfam('V') == theta_hat(*k_params('V')))
        l, r = side_identity(*k_params('V'), 'a')
        print('K side identity', nf(l) == nf(r))
        a, b = (nf(app(t, 'a')) for t in kfam('V'))
        print('K common reduct KN', a == b == kn('V', 'a'))
        print('kappa = K(S), leaves', KAPPA == kfam('S'), show(KAPPA[0]), '/', show(KAPPA[1]))
        print('not in schemas (V free and V <= 3 leaves)',
              all(schema_sides(t) == set() for v in ['V'] + normal_params(3) for t in kfam(v)))
        print('head-atom certificate', set(head_cert('V')) == {'10', '101', '1010'}, head_cert('V'))
        p, q = pos1_first_args('V')
        print('position 1 certificate', contains(q, P('v1 (S v1)')) and not contains(p, P('v1 (S v1)')), show(p), '|', show(q))
        return 0
    names = {n: s for n, s, _, _ in chains()}
    if argv[:1] == ['lean'] and len(argv) == 2 and argv[1] in names:
        print('\n'.join('  ' + l for l in lean_chain(names[argv[1]])))
        return 0
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
