# Stage 541 tests: Proposition N, Corollaries N1 / N2, Lemma T and Proposition L in TwinPropN.lean (R74 §1).
# Checked here, independently of the kernel: the M closure `rsM` of Corollary N2 is the closure of {1} under
# w -> M(v, w) for accepting v and meets no accepting value, and every small right-spine context is H-rejected;
# Proposition N's (N) is preserved and its inclusion holds on random (N)-terms at the P1-P4 fillers, while the
# control `y S` violates it; Proposition L's side condition (i) at the eight sides; the Lean file states the
# theorems and every theorem is pinned in Audit.lean with axioms within {propext, Quot.sound}.
import os
import random
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A

LEAN = os.path.join(D.U, 'TwinPropN.lean')
TEXT = open(LEAN).read()


def lean_rsM():
    return [int(x) for x in re.search(r'def rsM : List Nat := \[([^\]]*)\]', TEXT).group(1).split(',')]


# ---------------- Corollary N2: the M closure ----------------
def test_rsM_is_the_closure():
    acc = [v for v in range(40) if A.macc(v)]
    R = {1}
    todo = [1]
    while todo:
        w = todo.pop()
        for v in acc:
            x = A.md(v, w)
            if x not in R:
                R.add(x); todo.append(x)
    assert sorted(R) == lean_rsM()
    assert not any(A.macc(w) for w in R)


def test_pure_values_accepting():
    """the Lean proof uses only: every pure M value is accepting (closure of {0} under M)."""
    P = {0}
    changed = True
    while changed:
        new = {A.md(a, b) for a in P for b in P} - P
        changed = bool(new)
        P |= new
    assert all(A.macc(v) for v in P)


def _pures(n):
    if n == 1: return ['S']
    return [(f, x) for k in range(1, n) for f in _pures(k) for x in _pures(n - k)]


def test_small_right_spine_rejected():
    """every right-spine one-hole context with 2-8 leaves (625, one per shape) is H-rejected (Python mv)."""
    ctxs = {1: ['y']}
    count = 0
    for n in range(2, 9):
        ctxs[n] = [(f, c) for k in range(1, n) for f in _pures(k) for c in ctxs[n - k]]
        for t in ctxs[n]:
            assert A.one_y(t) and not A.macc(A.mv(t)), R5.show(t)
            count += 1
    assert count == 625


# ---------------- Proposition N in Python ----------------
def has_y(t):
    return t == 'y' or (t != 'S' and (has_y(t[0]) or has_y(t[1])))


def cond_n(t):
    if t in ('S', 'y'): return True
    f, c = t
    return (not has_y(f) or has_y(c)) and cond_n(f) and cond_n(c)


def steps(t, AB=None):
    """one-step reducts; with AB = (A, B) also the y-rule."""
    if t in ('S', 'y'): return []
    out = []
    f, x = t
    if f not in ('S', 'y') and f[0] not in ('S', 'y') and f[0][0] == 'S':
        out.append(((f[0][1], x), (f[1], x)))
    if AB and f == 'y':
        out.append(((AB[0], x), (AB[1], x)))
    out += [(g, x) for g in steps(f, AB)]
    out += [(f, y) for y in steps(x, AB)]
    return out


def reducts(t, depth, AB=None, cap=3000):
    seen = {t}; layer = [t]
    for _ in range(depth):
        nxt = []
        for u in layer:
            for v in steps(u, AB):
                if v not in seen and len(seen) < cap:
                    seen.add(v); nxt.append(v)
        layer = nxt
    return seen


def unapplied(u):
    """all terms unapplied in u (u itself and every right child)."""
    out = {u}; st = [u]
    while st:
        v = st.pop()
        if v in ('S', 'y'): continue
        out.add(v[1]); st += [v[0], v[1]]
    return out


def subterms(u):
    out = {u}
    if u not in ('S', 'y'): out |= subterms(u[0]) | subterms(u[1])
    return out


def rand_term(n, rng):
    if n == 1: return rng.choice(('S', 'S', 'y'))
    k = rng.randint(1, n - 1)
    return (rand_term(k, rng), rand_term(n - k, rng))


def fillers():
    out = []
    for p in A.PAIRS:
        t1, t2, _ = A.pairs()[p]
        for t in (t1, t2):
            tau = R5.parse(t)
            out.append((tau[0][1], tau[1]))
    return out


def test_prop_n_random():
    rng = random.Random(541)
    F = fillers()
    tested = fired = 0
    for _ in range(4000):
        t = rand_term(rng.randint(3, 7), rng)
        if not cond_n(t) or not has_y(t): continue
        AB = rng.choice(F)
        RY = reducts(t, 3, AB)
        RS = reducts(t, 3)
        assert all(cond_n(v) for v in RY)
        allowed = subterms(AB[0]) | subterms(AB[1])
        inert = set().union(*(unapplied(u) for u in RS))
        for v in RY:
            for w in unapplied(v):
                if not has_y(w) and w not in allowed:
                    assert w in inert, (R5.show(t), R5.show(w))
        tested += 1
        fired += any(len(R5.show(v)) > len(R5.show(t)) + 4 for v in RY)
    assert tested > 300 and fired > 50


def test_prop_n_control():
    """`y S` violates (N); one y-step shows `B S` unapplied, which no S-reduct of the normal `y S` shows."""
    t1, t2, _ = A.pairs()['P1']
    tau = R5.parse(t2)
    AB = (tau[0][1], tau[1])
    t = ('y', 'S')
    assert not cond_n(t)
    w = (AB[1], 'S')
    assert any(w in unapplied(v) for v in reducts(t, 1, AB))
    assert steps(t) == [] and w not in subterms(AB[0]) | subterms(AB[1])
    assert 'theorem ctl_propN' in TEXT


# ---------------- Proposition L: side condition (i) ----------------
def leaves(t):
    return 1 if t in ('S', 'y') else leaves(t[0]) + leaves(t[1])


def test_prop_l_condition_i():
    big = []
    for p in A.PAIRS:
        t1, t2, _ = A.pairs()[p]
        a, b = R5.parse(t1), R5.parse(t2)
        for tau, filler in ((a, b), (b, a)):
            proper = subterms(tau[0]) | subterms(tau[1])
            big.append(max(leaves(u) for u in proper))
            assert big[-1] <= leaves(filler)
    assert big == [5, 6, 5, 7, 6, 8, 6, 7]   # R74 §1.2


# ---------------- the Lean file ----------------
def test_theorems_stated():
    for n in ('stepY_nb', 'stepsY_nb', 'propN', 'tf_iff_hy', 'corN1', 'nb_rs', 'rsM_ok', 'rs_rejected',
              'notJoin_of_N', 'notJoin_rs', 'corN1_P1', 'corN1_P2', 'corN1_P3', 'corN1_P4', 'corN2_P1', 'corN2_P2',
              'corN2_P3', 'corN2_P4', 'c75_rs_P1', 'c75_rs_P2', 'c75_rs_P3', 'c75_rs_P4', 'ctl_propN', 'lemmaT', 'propL', 'condsOK_pairs', 'propL_sides'):
        assert re.search(r'^theorem %s\b' % n, TEXT, re.M), n


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    imp = 'import CombinatorCalculusPlayground.Universality.TwinPropN\n'
    assert imp in audit and imp in root
    assert 'native_decide' not in TEXT and 'sorry' not in TEXT and 'Classical' not in TEXT
    names = re.findall(r'^theorem (\S+)', TEXT, re.M)
    assert len(names) > 50
    for m in names:
        assert '#guard_msgs in #print axioms TwinPropN.%s\n' % m in audit, m
    for m in re.finditer(r"'(TwinPropN\S*)' (depends on axioms: \[([^\]]*)\]|does not depend)", audit):
        if m.group(3):
            assert set(m.group(3).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
