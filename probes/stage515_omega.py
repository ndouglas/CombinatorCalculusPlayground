# Stage 515: R60 §2 (Lemma Ω, ω-EQ, C60, Lemma U′) on small terms -- the Python twin of
# CombinatorCalculusPlayground/Universality/TwinOmega.lean.
#   For every normal pure-S τ with <= N leaves whose τ x normalises within the caps (x a free atom):
#     * Lemma Ω: the bottom function of N(τ x) (u in t1 (t2 (... (u x)))) is ω(τ), the first right-spine node of τ
#       (root downwards, the right child of S A B is B) not of the shape S A B;
#     * ω-EQ / C60: in each bucket of equal N(τ x) (R56 twin pairs), all members have the same ω, and no member is a
#       right-spine node of another;
#     * Lemma U′: no bucket holds both an `S u` and an `S a b` side.
#   `check(N, omega=...)` returns (stats, failures); the tests pass a wrong ω and expect failures.
#   C58 (TwinTowers.lean): `towers(B, H)` normalises S U_m b x for every normal b <= B leaves and m <= H and reports
#   (i) (M): the leaf counts of N(p_k) strictly grow, (ii) buckets of equal normal forms with different heights
#   (mixed tower twins; C58 says none); `extra` adds b's, e.g. the sides of `TWIN_PAIRS`, which make real
#   equal-height twin buckets. `alpha_space(A, K)`: R60 §1.3's check in α-space (no coincidence of (c_k, c_{k+1})).
# Independence: a separate normal-order reducer (no hash-consing), the definitions re-implemented from R60's text,
# not from the Lean file.
# CLI:  python3 probes/stage515_omega.py check [N]
import sys
from collections import defaultdict

USAGE = 'usage: stage515_omega.py check [N]'
sys.setrecursionlimit(20000)

def app(f, x): return ('app', f, x)

def leaves(t): return 1 if isinstance(t, str) else leaves(t[1]) + leaves(t[2])

def show(t):
    if isinstance(t, str): return t
    f, x = show(t[1]), show(t[2])
    return f + ' ' + (x if isinstance(t[2], str) else '(' + x + ')')

def is_sab(t):
    return not isinstance(t, str) and not isinstance(t[1], str) and t[1][1] == 'S'

def step(t):
    """One leftmost-outermost S-step, or None if t is normal."""
    if isinstance(t, str): return None
    f = t[1]
    if is_sab(f): return app(app(f[1][2], t[2]), app(f[2], t[2]))
    r = step(t[1])
    if r is not None: return app(r, t[2])
    r = step(t[2])
    if r is not None: return app(t[1], r)
    return None

def normalize(t, max_steps=4000, max_leaves=4000):
    for _ in range(max_steps):
        r = step(t)
        if r is None: return t
        if leaves(r) > max_leaves: return None
        t = r
    return None

def omega(t):
    while is_sab(t): t = t[2]
    return t

def omega_bad(t):
    """A wrong ω (for mutation tests): descends through every application's right child."""
    while not isinstance(t, str): t = t[2]
    return t

def bf(t):
    while not isinstance(t[2], str): t = t[2]
    return t[1]

def rspine(t):
    out = [t]
    while not isinstance(t, str):
        t = t[2]; out.append(t)
    return out

def normal_terms(n):
    """All normal pure-S terms with exactly n leaves: S, S a, S a b with a, b normal."""
    memo = {}
    def go(k):
        if k in memo: return memo[k]
        out = []
        if k == 1: out.append('S')
        else:
            out += [app('S', a) for a in go(k - 1)]
            for i in range(1, k - 1):
                for a in go(i):
                    for b in go(k - 1 - i): out.append(app(app('S', a), b))
        memo[k] = out
        return out
    return go(n)

def is_su(t): return not isinstance(t, str) and t[1] == 'S'

def check(N, omega=omega):
    stats = {'terms': 0, 'normalised': 0, 'capped': 0, 'buckets': 0, 'pairs': 0}
    fails = []
    buckets = defaultdict(list)
    for n in range(1, N + 1):
        for tau in normal_terms(n):
            stats['terms'] += 1
            w = normalize(app(tau, 'x'))
            if w is None:
                stats['capped'] += 1; continue
            stats['normalised'] += 1
            if bf(w) != omega(tau): fails.append(('omega', show(tau)))
            buckets[w].append(tau)
    for w, taus in buckets.items():
        if len(taus) < 2: continue
        stats['buckets'] += 1
        for i, t1 in enumerate(taus):
            for t2 in taus[i + 1:]:
                stats['pairs'] += 1
                if omega(t1) != omega(t2): fails.append(('omega-eq', show(t1), show(t2)))
                if t1 in rspine(t2) or t2 in rspine(t1): fails.append(('c60', show(t1), show(t2)))
                if (is_su(t1) and is_sab(t2)) or (is_su(t2) and is_sab(t1)): fails.append(('U', show(t1), show(t2)))
    return stats, fails

def tower(m):
    t = 'S'
    for _ in range(m): t = app('S', t)
    return t

def pseq(b, K):
    """p_0 .. p_K of Lemma T at x: p_0 = x, p_1 = b x, p_{k+2} = p_k p_{k+1}."""
    ps = ['x', app(b, 'x')]
    while len(ps) <= K: ps.append(app(ps[-2], ps[-1]))
    return ps[:K + 1]

def parse(s):
    """Parse 'S (S S) x' (left-associated application, atoms S and x)."""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0
    def seq():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == '(':
                pos += 1; a = seq(); pos += 1
            else:
                a = toks[pos]; pos += 1
            t = a if t is None else app(t, a)
        return t
    return seq()

# R56 twin pairs (common N(τ x)) found by the review census (normal τ <= 15 leaves): b-pairs for real equal-height
# tower twins (Lemma H's converse: S U_m b1, S U_m b2 twin at every m), and the ω = S S / S (S S) twin-side checks.
TWIN_PAIRS = [
    ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),                                  # ω = S, rh 2
    ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))'),              # ω = S S, rh 3
    ('S (S (S (S S) S) (S S S)) (S S)', 'S (S (S S (S S S)) (S (S S S) S)) (S S)'),              # ω = S S, rh 2
    ('S (S (S (S S) S) (S S S)) (S (S S))', 'S (S (S S (S S S)) (S (S S S) S)) (S (S S))'),      # ω = S (S S), rh 3
]

def towers(B, H, max_steps=4000, max_leaves=4000, extra=()):
    """All normal b <= B leaves plus the terms `extra`, heights <= H."""
    stats = {'b': 0, 'capped': 0, 'twins': 0}
    fails = []
    buckets = defaultdict(set)
    bs = [b for n in range(1, B + 1) for b in normal_terms(n)] + list(extra)
    for b in bs:
            stats['b'] += 1
            cs = [normalize(t, max_steps, max_leaves) for t in pseq(b, H + 1)]
            if any(cs[k] is not None and cs[k + 1] is not None and leaves(cs[k]) >= leaves(cs[k + 1])
                   for k in range(len(cs) - 1)):
                fails.append(('M', show(b)))
            for m in range(H + 1):
                w = normalize(app(app(app('S', tower(m)), b), 'x'), max_steps, max_leaves)
                if w is None: stats['capped'] += 1; continue
                if cs[m] is not None and cs[m + 1] is not None and w != app(app('S', cs[m]), cs[m + 1]):
                    fails.append(('T', show(b), m))
                buckets[w].add((m, b))
    for w, sides in buckets.items():
        hs = {m for m, _ in sides}
        if len(sides) > 1: stats['twins'] += 1
        if len(hs) > 1: fails.append(('C58', sorted((m, show(b)) for m, b in sides)))
    return stats, fails

def xterms(n):
    """All terms over {S, x} with exactly n leaves."""
    if n == 1: return ['S', 'x']
    return [app(f, a) for i in range(1, n) for f in xterms(i) for a in xterms(n - i)]

def has_x(t): return t == 'x' if isinstance(t, str) else has_x(t[1]) or has_x(t[2])

def cseq(alpha, K, max_steps=2000, max_leaves=2000):
    """R60 §1.1: c_0 = x, c_1 = α, c_{2l} = x c_1 c_3 … c_{2l−1}, c_{2l+1} = N(c_{2l−1} c_{2l}); None after a cap."""
    cs = ['x', alpha]
    while len(cs) <= K:
        k = len(cs)
        if k % 2 == 0:
            t = 'x'
            for i in range(1, k, 2): t = app(t, cs[i])
            cs.append(t)
        else:
            w = normalize(app(cs[k - 2], cs[k - 1]), max_steps, max_leaves)
            if w is None: break
            cs.append(w)
    return cs

def alpha_space(A, K):
    """R60 §1.3 check: over all normal x-containing applications α over {S, x} with <= A leaves, the pairs
    (c_k, c_{k+1}), k < K, never coincide for different (α, k). Returns (number of pairs, coincidences)."""
    seen, bad, count = {}, [], 0
    for n in range(2, A + 1):
        for alpha in xterms(n):
            if not has_x(alpha) or step(alpha) is not None: continue
            cs = cseq(alpha, K)
            for k in range(len(cs) - 1):
                key = (cs[k], cs[k + 1]); count += 1
                if key in seen and seen[key] != (alpha, k): bad.append((show(alpha), k, show(seen[key][0]), seen[key][1]))
                seen.setdefault(key, (alpha, k))
    return count, bad

def main(argv):
    if argv and argv[0] == 'check' and len(argv) <= 2:
        N = int(argv[1]) if len(argv) == 2 else 9
        stats, fails = check(N)
        print(stats)
        print('OK' if not fails else 'FAIL: %d, first %s' % (len(fails), fails[:3]))
        tstats, tfails = towers(7, 5, extra=[parse(b) for pr in TWIN_PAIRS for b in pr])
        print('towers', tstats)
        print('OK' if not tfails else 'FAIL: %d, first %s' % (len(tfails), tfails[:3]))
        return 0 if not fails and not tfails else 1
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
