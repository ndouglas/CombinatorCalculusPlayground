# Stage 546 tests: Claim P, pure C82 => C77, the C81 control and Lemmas RB / RT in TwinClaimP.lean (R77 §1, §2.2).
# Checked here, independently of the kernel: the C81 counterexample at P1 side 2 (one disjoint parallel step of
# tau' S p, p one S-step from tau); Lemma RT's one-term form (the last right-spine node of nf(G a) is rt(G) a) on
# every normal G with 2-10 leaves; Lemmas RB / RT on P1 and kappa; the Lean file states the theorems, contains no sorry /
# native_decide / Classical, and every theorem is pinned in Audit.lean with axioms within {propext, Quot.sound}.
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
LEAN = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality', 'TwinClaimP.lean')
AUDIT = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')
TEXT = open(LEAN).read()

S = 'S'
A_ATOM = 'a'


def ap(*ts):
    t = ts[0]
    for x in ts[1:]:
        t = (t, x)
    return t


# ---------------- reduction ----------------
def step(t):
    """one leftmost-outermost S-step, or None if normal."""
    if isinstance(t, tuple):
        f, c = t
        if isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == S:
            return ((f[0][1], c), (f[1], c))
        s = step(f)
        if s is not None:
            return (s, c)
        s = step(c)
        if s is not None:
            return (f, s)
    return None


def size(t):
    return size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1


def nf(t, cap=3000, leaf_cap=4000):
    for _ in range(cap):
        s = step(t)
        if s is None:
            return t
        t = s
        if size(t) > leaf_cap:
            return None
    return None


def rt(g):
    while isinstance(g, tuple) and isinstance(g[0], tuple) and g[0][0] == S:
        g = g[1]
    return g


def spine(t):
    out = [t]
    while isinstance(t, tuple):
        t = t[1]
        out.append(t)
    return out


def last_fun(t):
    """the function part of the last right-spine node of t."""
    while isinstance(t, tuple) and isinstance(t[1], tuple):
        t = t[1]
    return t[0]


# ---------------- the C81 counterexample (P1 side 2) ----------------
A1 = ap(S, ap(S, S), S)
B1 = ap(S, S, S)
TAU2 = ap(S, ap(S, S, ap(S, S, S)), ap(S, ap(S, S, S), S))
P = ap(S, ap(S, S, ap(S, S), S), ap(S, ap(S, S, S), S))


def args_of(t):
    """argument occurrences (right children of application nodes)."""
    out = []
    while isinstance(t, tuple):
        out.append(t[1])
        out.extend(args_of(t[1]))
        t = t[0]
    return out


def test_c81_counterexample():
    # p -> tau in one S-step (the redex S S (S S) S inside p)
    assert step(P) == TAU2
    # one disjoint parallel step of tau' S p: the head redex S A B S and the redex inside p
    head = (ap(A1, S), ap(B1, S))
    assert (head, step(P)) == ap(A1, S, ap(B1, S), TAU2)
    assert TAU2 in args_of(ap(A1, S, ap(B1, S), TAU2))
    # no argument shows tau in 0 steps
    for q in (S, P):
        assert q != TAU2 and TAU2 not in args_of(q)


# ---------------- Lemmas RB / RT ----------------
def normal_terms(n):
    if n == 1:
        return [S]
    out = []
    for k in range(1, n):
        for f in normal_terms(k):
            for x in normal_terms(n - k):
                t = (f, x)
                if step(t) is None:
                    out.append(t)
    return out


def test_rt_last_exhaustive():
    """every normal G with 2-10 leaves (1,373) whose nf(G a) is reached within the caps."""
    pool = [t for n in range(2, 11) for t in normal_terms(n)]
    checked = 0
    for G in pool:
        N = nf((G, A_ATOM))
        if N is None:
            continue
        assert last_fun(N) == rt(G)
        checked += 1
    assert len(pool) == 1373 and checked >= 1300


def rb_rt(x, y):
    N1, N2 = nf((x, A_ATOM)), nf((y, A_ATOM))
    assert N1 is not None and N1 == N2
    B, B2 = x[1], y[1]
    M, M2 = nf((B, A_ATOM)), nf((B2, A_ATOM))
    sp = spine(N1)
    assert M in sp and M2 in sp
    assert M in spine(M2) or M2 in spine(M)
    assert rt(B) == rt(B2)


def test_rb_rt_P1():
    rb_rt(ap(S, A1, B1), TAU2)


def test_rb_rt_kappa():
    k1 = ap(S, ap(S, ap(S, S), ap(S, ap(S, S), S)), ap(S, ap(S, S, ap(S, S)), S))
    k2 = ap(S, ap(S, ap(S, ap(S, S), S), ap(S, ap(S, S, ap(S, S)), S)), ap(S, ap(S, ap(S, S, S)), S))
    rb_rt(k1, k2)


# ---------------- the Lean file ----------------
STATED = ['claimP', 'c77_of_c82', 'c77_of_c82_TT', 'c81_counterexample', 'c82yP_of_c82y', 'c77_of_c82yP',
          'c82yP_of_c82', 'credS_of_cred', 'c77_of_pureC82', 'c77_of_pureC82_TT', 'c77At_of_TT', 'c77_P1', 'c77_P2',
          'c77_P3', 'c77_P4', 'c77_census20', 'not_c81y', 'c81_witness_not_cred', 'c82yP_of_c81y', 'lemmaRB',
          'rt_last', 'lemmaRT_gen', 'lemmaRT', 'lemmaRB_kappa', 'lemmaRT_kappa', 'rt_eq_omega',
          'c82_of_c82yP', 'c82_iff_c82yP_TT', 'c82_of_c82y_TT', 'not_c81', 'c81_counterexample_S', 'c82_of_c81',
          'abs3_dead']


def test_lean_states_theorems():
    names = set(re.findall(r'^theorem (\S+)', TEXT, re.M))
    for n in STATED:
        assert n in names, n
    assert re.search(r'^def C82 \(A B τ : Tm\) : Prop :=', TEXT, re.M)
    assert re.search(r'^def C77 \(A B τ : Tm\) : Prop :=', TEXT, re.M)


def test_no_forbidden():
    code = re.sub(r'/--.*?-/', '', TEXT, flags=re.S)
    code = re.sub(r'--.*', '', code)
    for bad in ('sorry', 'native_decide', 'Classical', 'admit', 'axiom ', 'implemented_by'):
        assert bad not in code, bad


def test_every_theorem_pinned():
    audit = open(AUDIT).read()
    pins = dict(re.findall(r"/-- info: 'TwinClaimP\.(\S+)' (.*?) -/", audit))
    names = re.findall(r'^theorem (\S+)', TEXT, re.M)
    assert names
    for n in names:
        assert n in pins, n
        m = re.match(r'depends on axioms: \[(.*)\]', pins[n])
        assert pins[n] == 'does not depend on any axioms' or (
            m and set(x.strip() for x in m.group(1).split(',')) <= {'propext', 'Quot.sound'}), (n, pins[n])
