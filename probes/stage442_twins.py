# Stage 442: the twin pair P1 -- the Python twin of CombinatorCalculusPlayground/Universality/Twins.lean.
# Twins are distinct S normal forms y1 != y2 with y1 a ->* N a <-* y2 a for every a.  The (F6)/(G7) census says the only
# pair (among the S a b normal forms whose y v normalises; scratch) with <= 12 leaves is P1 (y1 = S (S (S S) S) (S S S), 8 leaves; y2 = S (S S (S S S)) (S (S S S) S), 11 leaves), with
# common normal form  twinN a = a W (a W (S a W)),  W = a (S a) (S a (S a))  (Lean `twinN`, `twin1_app`, `twin2_app`).
# Lean twins: `twin_app_joinable` (joinable under application), `twin_ne` (bare twins not convertible),
# `twin_fill_joinable` (contexts whose holes are all applied: AppliedHoles C -> fill C y1 ~ fill C y2).
# Terms are nested tuples ('app', f, x) over the atoms 'S' and variables ('a', 'v', ...); contexts add the atom 'hole'.
# CAVEAT: this probe's census covers only y v that normalise within STEPS=3000 steps / LEAVES=20000 leaves and drops the
# rest (twin_census returns the dropped count; measured drops per size 5 / 19 / 85 / 323 at exactly 10 / 11 / 12 / 13 leaves).
# Self-contained: a small pure-Python leftmost-outermost reducer (S x y z -> x z (y z)), capped at STEPS steps and LEAVES
# leaves; no hash-consing (the terms are tiny), single process.
# CLI:  python3 probes/stage442_twins.py census N      (S a b normal forms with <= N leaves: counts, groups, pairs)
#       python3 probes/stage442_twins.py nf "S S S S"  (normal form of a parsed term, or 'cap')
import sys
# nf/step/leaves recurse on term depth; the limit is raised only inside nf and joins' step loop (see _deep).
from contextlib import contextmanager

@contextmanager
def _deep():
    old = sys.getrecursionlimit(); sys.setrecursionlimit(100000)
    try: yield
    finally: sys.setrecursionlimit(old)
STEPS, LEAVES = 3000, 20000

def app(f, x): return ('app', f, x)

def P(s):
    """Parse an S-term string (left-associated application, parentheses); atoms are bare tokens."""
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

def leaves(t):
    n, st = 0, [t]
    while st:
        u = st.pop()
        if isinstance(u, tuple): st.append(u[1]); st.append(u[2])
        else: n += 1
    return n

def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[2]); t = t[1]
    args.reverse(); return t, args

def apps(h, args):
    for x in args: h = app(h, x)
    return h

class Cap(Exception): pass

def nf(t, steps=STEPS, leaf_cap=LEAVES):
    """Leftmost-outermost normal form of t, or None if it exceeds the step / leaf cap."""
    budget = [steps]
    def norm(u):
        h, args = spine(u)
        while h == 'S' and len(args) >= 3:
            budget[0] -= 1
            if budget[0] < 0: raise Cap
            x, y, z = args[:3]
            h, args = spine(apps(app(app(x, z), app(y, z)), args[3:]))
            if budget[0] % 64 == 0 and leaves(apps(h, args)) > leaf_cap: raise Cap
        return apps(h, [norm(a) for a in args])
    try:
        with _deep(): r = norm(t)
    except (Cap, RecursionError):
        return None
    return r if leaves(r) <= leaf_cap else None

def step(t):
    """One leftmost-outermost step, or None if t is normal."""
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        x, y, z = args[:3]
        return apps(app(app(x, z), app(y, z)), args[3:])
    for i, a in enumerate(args):
        r = step(a)
        if r is not None: return apps(h, args[:i] + [r] + args[i + 1:])
    return None

def joins(t, u, steps=STEPS):
    """t and u join: BOTH normalise within the caps to the SAME normal form (confluence makes this exact when both
    normalise).  If either does not normalise, fall back to a bounded common-reduct check along the two leftmost-outermost
    sequences (<= steps steps each); True only if a common term is found, so False there is 'not found', not 'distinct'."""
    a, b = nf(t, steps), nf(u, steps)
    if a is not None and b is not None: return a == b
    def seq(x):
        out = {x}
        for _ in range(steps):
            with _deep(): x = step(x)
            if x is None or leaves(x) > LEAVES: break
            out.add(x)
        return out
    return bool(seq(t) & seq(u))

def twin_nf(y, v):
    """Normal form of y v for the variable/atom v (None if capped)."""
    return nf(app(y, v))

def nfs_sab(n):
    """All S normal forms S a b with exactly n leaves (a, b normal forms): such y are the only twin candidates
    (S and S a are normal but are not twins; S a b c is a redex)."""
    out = []
    for k in range(1, n - 1):
        for a in _nfs(k):
            for b in _nfs(n - 1 - k): out.append(app(app('S', a), b))
    return out

_MEMO = {}
def _nfs(n):
    """All S normal forms with exactly n leaves: S, S a, S a b (a, b normal forms)."""
    if n in _MEMO: return _MEMO[n]
    if n == 1: r = ['S']
    else:
        r = [app('S', a) for a in _nfs(n - 1)]
        r += [app(app('S', a), b) for k in range(1, n - 1) for a in _nfs(k) for b in _nfs(n - 1 - k)]
    _MEMO[n] = r; return r

def census(max_leaves, v='v'):
    """Per-size stats and the pairs: {n: (count of S a b nfs, how many y v normalise)}, set of frozenset pairs."""
    groups, stats = {}, {}
    for n in range(3, max_leaves + 1):
        ys = nfs_sab(n); ok = 0
        for y in ys:
            r = twin_nf(y, v)
            if r is None: continue
            ok += 1; groups.setdefault(r, []).append(y)
        stats[n] = (len(ys), ok)
    pairs = set()
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)): pairs.add(frozenset({g[i], g[j]}))
    return stats, pairs

def twin_census(max_leaves):
    """(pairs, dropped): pairs of distinct S a b normal forms with <= max_leaves leaves and the same normal form of y v,
    and the number of candidates y DROPPED because y v does not normalise within STEPS steps / LEAVES leaves.  CAVEAT: the
    pairs cover only the y v that normalise; a dropped y is neither a twin nor separated (measured per size: 5 / 19 / 85 / 323
    dropped at exactly 10 / 11 / 12 / 13 leaves; cumulative 5 / 24 / 109)."""
    stats, pairs = census(max_leaves)
    return pairs, sum(n - ok for n, ok in stats.values())

# ---- contexts: 'hole', 'S', ('app', f, x) -- mirrors Lean Ctx / fill / AppliedHoles ----
def fill(c, y):
    if c == 'hole': return y
    if c == 'S': return 'S'
    return app(fill(c[1], y), fill(c[2], y))

def applied_holes(c):
    """Lean AppliedHoles: bare hole False; S True; app hole x needs x; app f x (f not hole) needs both."""
    if c == 'hole': return False
    if c == 'S': return True
    if c[1] == 'hole': return applied_holes(c[2])
    return applied_holes(c[1]) and applied_holes(c[2])

def show(t):
    if isinstance(t, str): return t
    f, x = t[1], t[2]
    return show(f) + ' ' + (show(x) if isinstance(x, str) else '(' + show(x) + ')')

if __name__ == '__main__':
    if sys.argv[1] == 'census':
        stats, pairs = census(int(sys.argv[2]))
        for n, (c, ok) in stats.items(): print('leaves', n, 'S a b nfs', c, 'normalise', ok)
        for p in pairs: print('PAIR', ' ~ '.join(sorted(show(y) for y in p)))
    elif sys.argv[1] == 'nf':
        r = nf(P(sys.argv[2])); print('cap' if r is None else show(r))
