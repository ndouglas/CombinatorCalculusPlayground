# Stage 550 tests: BEKW Question 10 in the kernel (Universality/Q10.lean). Checked here, independently of Lean, on
# the tracked Fig. 14 table (stage468_hnfaut.TAB): the rank `rk` of Q10.lean strictly increases along every
# transition d(p, c) != 34 except the single loop d(13, 0) = 13; no transition yields state 0; row 34 is constant;
# the state of every non-hnf engine chain eventually loops at 13 only through items in state 0. Also: the control
# terms' states; Q10 holds on all S-terms <= 9 leaves (head reduction finds an hnf iff the state is not 34, within
# 400 head steps); the external hypotheses of q10_iff are literally those of Theorem B (items_unbounded_of_noHnf);
# every theorem is pinned in Audit.lean with axioms within {propext, Quot.sound}; no sorry / native_decide /
# Classical / axiom in the file.
import os
import re

import stage468_hnfaut as G

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
Q10 = open(os.path.join(U, 'Q10.lean')).read()


def lean_rk():
    m = re.search(r'def rk : List Nat := \[([^\]]*)\]', Q10)
    return [int(x) for x in m.group(1).replace('\n', ' ').split(',')]


def test_rank_increases_except_loop():
    rk = lean_rk()
    assert len(rk) == G.N == 35
    exceptions = [(p, c) for p in range(35) for c in range(35)
                  if G.d(p, c) != G.INF and not rk[p] < rk[G.d(p, c)]]
    assert exceptions == [(13, 0)]
    assert G.d(13, 0) == 13


def test_no_transition_into_zero_and_row34():
    assert all(G.d(p, c) != 0 for p in range(35) for c in range(35))
    assert all(G.d(G.INF, c) == G.INF for c in range(35))


def test_chain_gfp():
    """the states from which an infinite backward chain avoiding 34 exists: R80's gfp {10, 13, 20, 23, 24, 25}."""
    P = set(range(34))
    while True:
        Q = {s for s in P if any(G.d(p, c) == s for p in P for c in range(35))}
        if Q == P: break
        P = Q
    assert P == {10, 13, 20, 23, 24, 25}


def test_controls_states():
    for s, v in (('S S S S', 11), ('S S S (S S S)', 22), ('S S S (S (S S)) (S S)', 24),
                 ('S (S S S) S (S S S)', 34)):
        assert G.state(G.parse(s)) == v, s
    for name, v in (('ctl_SSSS', 11), ('ctl_SSS_SSS', 22), ('ctl_review', 24), ('ctl_noHnf', 34)):
        assert re.search(r'theorem %s : HnfAut\.st .* = %d := by decide' % (name, v), Q10), name


def test_q10_small_terms():
    """K-free terms <= 9 leaves: state 34 iff head reduction finds no hnf within 400 steps."""
    n34 = nh = 0
    for t in _terms(9):
        hnf = G.head_hnf_steps(t, 400) is not None
        inf = G.state(t) == G.INF
        assert hnf != inf, G.show(t)
        n34 += inf; nh += hnf
    assert n34 > 0 and nh > 0


def _terms(nmax):
    by = {1: ['S']}
    for n in range(2, nmax + 1):
        by[n] = [(a, b) for k in range(1, n) for a in by[k] for b in by[n - k]]
    return [t for n in by for t in by[n]]


def test_hypotheses_are_theorem_b():
    desc = open(os.path.join(U, 'Descent.lean')).read()
    m = re.search(r'theorem items_unbounded_of_noHnf (\(O : HnfOracle\) \(htop : TopTerm\) \(h14 : [^)]*\))', desc)
    hyp = m.group(1)
    for name in ('q10_terms', 'q10_head', 'q10_iff'):
        assert re.search(r'theorem %s %s' % (name, re.escape(hyp)), Q10), name
    assert 'theorem st_eng_eq_34 {G b c : Nat → Term} (h : IsStream G b c) (hk : KFree (eng G b 0))\n' \
           '    (h14 : ∀ t, KFree t → ¬ ArgSpiral t)' in Q10
    assert 'theorem q10_iff' in Q10 and 'HnfAut.st t = 34 ↔ NoHnf t' in Q10


def test_clean_and_pinned():
    for bad in ('sorry', 'native_decide', 'Classical', 'axiom '):
        assert bad not in Q10, bad
    audit = open(os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert 'import CombinatorCalculusPlayground.Universality.Q10\n' in audit
    assert 'import CombinatorCalculusPlayground.Universality.Q10\n' in root
    names = re.findall(r'^theorem (\S+)', Q10, re.M)
    assert {'st_eng_eq_34', 'q10_terms', 'q10_head', 'q10_iff'} <= set(names)
    for m in names:
        assert '#guard_msgs in #print axioms Q10.%s\n' % m in audit, m
    for m in re.finditer(r"'(Q10\.\S+)' (depends on axioms: \[([^\]]*)\]|does not depend)", audit):
        if m.group(3):
            assert set(m.group(3).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
