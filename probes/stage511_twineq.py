# Stage 511: the table facts of the generic twin layer -- the Python twin of
# CombinatorCalculusPlayground/Universality/TwinEQ.lean (R58 §4.2, §4.3).
#   BEKW (`HnfAut.tab`, parsed from HnfAut.lean, d(a, b) = tab[a][b] % 35, missing entries 34):
#     * arity-1 rows are pairwise distinct except rows 23 = 34 (constant 34)  => st-EQ for every TwinPair, since a
#       normal K-free term is never in state 34 and every state has a closed K-free realiser (35 realisers below);
#     * arity-2 classes {8, 29, 32}, {9, 22}, {10, 23, 24, 25, 33, 34} (why arity collapse stays in C44').
#   M (`CertAut.mrows`, 6 bits per entry, 40 states, S = 0), parsed from CertAut.lean:
#     * closed values {0, 2, 4, 6, 7, 9, 10, 11}; no application of closed values is 0 (so M(a) = 0 iff a = S);
#     * M(S a b) = 4 whenever M(a) != 0; M(S S b) in {4, 7, 9, 10}, with pairwise distinct rows; row 1 = row 4.
#   `check(T, MR)` returns the list of failed facts (empty = all hold); the tests perturb one entry and expect failure.
#   `lean_realisers(T)` emits the realiser block of TwinEQ.lean (`-- BEGIN rz` ... `-- END rz`).
# CLI:  python3 probes/stage511_twineq.py check     (all facts)
#       python3 probes/stage511_twineq.py lean      (the Lean realiser block)
import os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground', 'Universality')
USAGE = 'usage: stage511_twineq.py check | lean'

# ## Parsing the Lean sources

def load_bekw(path=os.path.join(ROOT, 'HnfAut.lean')):
    src = open(path).read()
    i = src.index('def tab'); j = src.index('-- END tab')
    body = src[i:j]; body = body[body.index('[') + 1:]
    return [[int(x) for x in r.split(',')] for r in re.findall(r'\[([0-9,\s]+)\]', body)]

def load_m(path=os.path.join(ROOT, 'CertAut.lean')):
    src = open(path).read()
    b = src[src.index('def mrows'):]
    b = b[b.index('[') + 1:b.index(']')]
    return [int(x) for x in re.findall(r'\d+', b)]

def bd(T, a, b):
    r = T[a] if a < len(T) else []
    return (r[b] if b < len(r) else 34) % 35

def md(MR, a, b):
    return ((MR[a] if a < len(MR) else 0) >> (6 * b)) % 64

def set_md(MR, a, b, v):
    """A copy of MR with entry (a, b) set to v."""
    out = list(MR)
    out[a] = (out[a] & ~(63 << (6 * b))) | (v << (6 * b))
    return out

def mrow(MR, m):
    return tuple(md(MR, m, x) for x in range(40))

# ## Terms ('S' or ('app', f, x))

def app(f, x): return ('app', f, x)

def leaves(t): return 1 if isinstance(t, str) else leaves(t[1]) + leaves(t[2])

def bst(T, t): return 0 if t == 'S' else bd(T, bst(T, t[1]), bst(T, t[2]))

def mterm(MR, t): return 0 if t == 'S' else md(MR, mterm(MR, t[1]), mterm(MR, t[2]))

def show(t):
    if isinstance(t, str): return t
    x = t[2]
    return show(t[1]) + ' ' + (x if isinstance(x, str) else '(' + show(x) + ')')

# ## BEKW facts

def row_classes(d, n, arity):
    """Classes (size >= 2) of states with equal rows at the given arity (arity 1: b -> d(a, b))."""
    def row(a):
        if arity == 1: return tuple(d(a, b) for b in range(n))
        return tuple(d(d(a, b), c) for b in range(n) for c in range(n))
    cls = {}
    for a in range(n): cls.setdefault(row(a), []).append(a)
    return sorted(tuple(v) for v in cls.values() if len(v) > 1)

def realisers(T):
    """For each reachable state, a K-free S-term realising it (fewest leaves, ties by first found)."""
    rz = {0: 'S'}
    changed = True
    while changed:
        changed = False
        items = sorted(rz.items())
        for _, f in items:
            for _, x in items:
                t = app(f, x); s = bst(T, t)
                if s not in rz or leaves(t) < leaves(rz[s]):
                    rz[s] = t; changed = True
    return rz

def inj_below_34(T):
    rows = [tuple(bd(T, a, b) for b in range(35)) for a in range(34)]
    return len(set(rows)) == 34

# ## M facts

def m_closed(MR):
    R = {0}
    while True:
        new = {md(MR, a, b) for a in R for b in R} - R
        if not new: return R
        R |= new

# ## Schema sides (Θ, Ω_k, K(V)) -- M = 4 for every side

def _P(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def expr():
        t = None
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            tok = toks[pos[0]]; pos[0] += 1
            if tok == '(':
                a = expr(); pos[0] += 1
            else: a = tok
            t = a if t is None else app(t, a)
        return t
    return expr()

def _subst(t, env):
    if isinstance(t, str): return env.get(t, t)
    return app(_subst(t[1], env), _subst(t[2], env))

def _swrap(k, a):
    for _ in range(k): a = app('S', a)
    return a

def schema_sides(params=('S', 'S S', 'S (S S)', 'S S S', 'S (S S) S')):
    ps = [_P(p) for p in params]
    out = []
    for X in ps:
        for Y in ps:
            env = {'X': X, 'Y': Y}
            out.append(('Theta1', _subst(_P('S (S (S S) Y) (S X Y)'), env)))
            out.append(('Theta2', _subst(_P('S (S Y (S X Y)) (S (S S X) Y)'), env)))
            for k in range(4):
                e = dict(env, A=_swrap(k, _P('S (S S)')), B=_swrap(k, app('S', X)),
                         A2=_swrap(k, _subst(_P('S S (S X)'), env)), B2=_swrap(k, _subst(_P('S (S S X)'), env)))
                out.append(('Omega1_%d' % k, _subst(_P('S (S A Y) (S B Y)'), e)))
                out.append(('Omega2_%d' % k, _subst(_P('S (S A2 Y) (S B2 Y)'), e)))
        env = {'V': X}
        out.append(('K1', _subst(_P('S (S (S S) (S (S V) S)) (S (S S (S V)) S)'), env)))
        out.append(('K2', _subst(_P('S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S)'), env)))
    return out

# ## The whole check

def check(T, MR):
    fails = []
    d = lambda a, b: bd(T, a, b)
    if row_classes(d, 35, 1) != [(23, 34)]: fails.append('BEKW arity-1 row classes != [(23, 34)]')
    if not inj_below_34(T): fails.append('BEKW arity-1 rows below 34 not injective')
    rz = realisers(T)
    if sorted(rz) != list(range(35)): fails.append('BEKW: not every state realised')
    R = m_closed(MR)
    if sorted(R) != [0, 2, 4, 6, 7, 9, 10, 11]: fails.append('M closed values')
    if any(md(MR, a, b) == 0 for a in R for b in R): fails.append('M: 0 produced by an application')
    if {md(MR, md(MR, 0, a), b) for a in R - {0} for b in R} != {4}: fails.append('M(S a b) != 4')
    ssb = {md(MR, md(MR, 0, 0), b) for b in R}
    if not ssb <= {4, 7, 9, 10}: fails.append('M(S S b) outside {4, 7, 9, 10}')
    if len({mrow(MR, m) for m in (4, 7, 9, 10)}) != 4: fails.append('M rows 4, 7, 9, 10 not distinct')
    if mrow(MR, 1) != mrow(MR, 4): fails.append('M row 1 != row 4')
    return fails

# ## Lean emission

def lean_term(t):
    if t == 'S': return 'S'
    f, x = lean_term(t[1]), lean_term(t[2])
    return 'app %s %s' % (f if t[1] == 'S' else '(' + f + ')', x if t[2] == 'S' else '(' + x + ')')

def lean_realisers(T):
    rz = realisers(T)
    lines = ['def rz : List Term := [']
    for s in range(35):
        lines.append('  %s%s  -- %d: %s' % (lean_term(rz[s]), ',' if s < 34 else ']', s, show(rz[s])))
    return lines

def main(argv):
    if argv == ['check']:
        T, MR = load_bekw(), load_m()
        fails = check(T, MR)
        d = lambda a, b: bd(T, a, b)
        print('BEKW arity-1 classes', row_classes(d, 35, 1), 'arity-2 classes', row_classes(d, 35, 2))
        print('M closed values', sorted(m_closed(MR)), 'side M values', sorted({mterm(MR, t) for _, t in schema_sides()}))
        print('OK' if not fails else 'FAIL: ' + '; '.join(fails))
        return 0 if not fails else 1
    if argv == ['lean']:
        print('\n'.join(lean_realisers(load_bekw())))
        return 0
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
