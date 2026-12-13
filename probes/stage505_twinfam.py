# Stage 505: the three parametric twin families of R54 -- the Python twin of
# CombinatorCalculusPlayground/Universality/TwinFamilies.lean.
#   T(X) = S (S (S S) S) (S X S)          / S (S S (S X S)) (S (S S X) S)           (T(S) = P1, T(S S) = P2)
#   U(X) = S (S (S (S S)) S) (S (S X) S)  / S (S (S S (S X)) S) (S (S (S S X)) S)   (U(S) = P4)
#   V(X) = S (S (S S) (S S)) (S X (S S))  / S (S (S S) (S X (S S))) (S (S S X) (S S))  (V(S) = P3)
# With the parameter X and the argument v both free atoms, both sides of each family reduce (leftmost-outermost) to one
# common term FN(X, v); reduction is closed under substitution and the contraction paths never enter X or v, so the law
# holds for every X and every v (the Lean lemmas replay the same paths).  `lean_chain` emits those paths as `refine`
# lines.  Reuses the reducer of stage442_twins (tuples ('app', f, x), atoms 'S' and free names).
# CLI:  python3 probes/stage505_twinfam.py check        (symbolic laws + concrete instances, parameters <= 5 leaves)
#       python3 probes/stage505_twinfam.py lean FAM SIDE (the Lean `refine` chain of side 0 / 1 of family FAM)
import sys
from stage442_twins import P, app, nf, step, show, spine, apps, _nfs, _deep

FAMILIES = {
    'T': ('S (S (S S) S) (S X S)', 'S (S S (S X S)) (S (S S X) S)'),
    'U': ('S (S (S (S S)) S) (S (S X) S)', 'S (S (S S (S X)) S) (S (S (S S X)) S)'),
    'V': ('S (S (S S) (S S)) (S X (S S))', 'S (S (S S) (S X (S S))) (S (S S X) (S S))'),
}
# number of leftmost-outermost S contractions of (side 0, side 1) applied to v, X free
CHAIN_LENGTHS = {'T': (8, 10), 'U': (12, 10), 'V': (10, 12)}

def subst(t, name, val):
    if t == name: return val
    if isinstance(t, tuple): return app(subst(t[1], name, val), subst(t[2], name, val))
    return t

def instance(fam, x):
    """(tau1, tau2) of family `fam` at parameter x (a term, or the free atom 'X')."""
    return tuple(subst(P(s), 'X', x) for s in FAMILIES[fam])

def side_nf(fam, side):
    """Normal form of tau_side(X) v with X, v free."""
    return nf(app(instance(fam, 'X')[side], 'v'))

def family_nf(fam):
    """The common normal form FN(X, v); asserts that both sides agree."""
    a, b = side_nf(fam, 0), side_nf(fam, 1)
    assert a is not None and a == b, fam
    return a

def normal_params(n):
    """All S normal forms with <= n leaves."""
    return [x for k in range(1, n + 1) for x in _nfs(k)]

def concrete_join(fam, x):
    """tau1(x) v and tau2(x) v normalise to the same term (v free)."""
    a, b = (nf(app(t, 'v')) for t in instance(fam, x))
    return a is not None and a == b

def lo_path(t):
    """Path ('L'/'R' string) of the leftmost-outermost S redex of t, or None if t is normal."""
    h, args = spine(t)
    if h == 'S' and len(args) >= 3: return 'L' * (len(args) - 3)
    for i, a in enumerate(args):
        p = lo_path(a)
        if p is not None: return 'L' * (len(args) - 1 - i) + 'R' + p
    return None

def contract_at(t, path):
    if not path:
        h, args = spine(t)
        assert h == 'S' and len(args) == 3, show(t)
        x, y, z = args
        return app(app(x, z), app(y, z))
    if path[0] == 'L': return app(contract_at(t[1], path[1:]), t[2])
    return app(t[1], contract_at(t[2], path[1:]))

def lo_paths(t, cap=1000):
    out = []
    with _deep():
        while len(out) < cap:
            p = lo_path(t)
            if p is None: return out
            out.append(p); t = contract_at(t, p)
    raise RuntimeError('cap')

def replay(t, paths):
    for p in paths: t = contract_at(t, p)
    return t

def lean_step(path):
    s = 'Step.S_red _ _ _'
    for c in reversed(path): s = 'Step.app%s (%s)' % (c, s)
    return s

def lean_chain(t):
    return ['refine Steps.tail (%s) ?_' % lean_step(p) for p in lo_paths(t)] + ['exact Steps.refl _']

USAGE = 'usage: stage505_twinfam.py check | lean {T,U,V} {0,1}'

def main(argv):
    if argv[:1] == ['check'] and len(argv) == 1:
        for fam in FAMILIES:
            ok = all(concrete_join(fam, x) for x in normal_params(5))
            print(fam, 'FN =', show(family_nf(fam)), 'steps', CHAIN_LENGTHS[fam], 'concrete<=5', ok)
        return 0
    if argv[:1] == ['lean'] and len(argv) == 3 and argv[1] in FAMILIES and argv[2] in ('0', '1'):
        print('\n'.join('  ' + l for l in lean_chain(app(instance(argv[1], 'X')[int(argv[2])], 'v'))))
        return 0
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
