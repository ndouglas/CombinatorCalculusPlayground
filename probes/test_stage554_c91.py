# Stage 554 tests: the C91 rank certificate (Universality/C91.lean), checked independently of Lean on the tracked
# Fig. 14 table (stage468_hnfaut.TAB, compared here with HnfAut.lean's `tab`). Guards: R81's pair-gfp (arity-1 runs
# folded, the other child equal or a disagreeing pair in the current set) shrinks 1122, 528, 78, 2, 0; without folding
# it stalls at the 5 / 10 / 23 pairs (the reason for `lit_hnf1`); C91.lean's `rkTab` is exactly the drop-out level of
# that iteration; the certificate's conditions hold with no column folding (full 35^2 x 35^2 both-children check) and
# with the class folding as written in Lean (cls / rep / sig); the Stage 554 theorems are pinned in Audit.lean.
# Adapted from the Stage 554 reviewer's gfp.py.
import os
import re

import stage468_hnfaut as G

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
C91 = open(os.path.join(U, 'C91.lean')).read()
N, INF = G.N, G.INF


def d(a, b):
    return G.d(a, b)


def d0(x):
    return d(0, x)


def dis(x, y):
    return x != y and x != INF and y != INF


DIS = {(x, y) for x in range(N) for y in range(N) if dis(x, y)}


def rows_of(block):
    return [[int(v) for v in r.split(',')] for r in re.findall(r'\[([0-9,\s]+)\]', block)]


def lean_list(name):
    m = re.search(r'def %s : List Nat := \[([^\]]*)\]' % name, C91)
    return [int(v) for v in m.group(1).split(',')]


def lean_table(name, nxt):
    i = C91.index('def %s' % name)
    return rows_of(C91[i:C91.index(nxt, i)])


RK = lean_table('rkTab', 'def clsTab')
CLS = lean_list('clsTab')
REP = lean_list('repTab')
SIG = lean_table('sigTab', '\n\n')


def binparents(Z):
    eq = [(l, l) for l in range(N)]
    out = set()
    for (a, c) in Z:
        for (b, e) in eq + list(Z):
            for P in ((d(d0(a), b), d(d0(c), e)), (d(d0(b), a), d(d0(e), c))):
                if dis(*P):
                    out.add(P)
    return out


def unclose(S):
    S = set(S)
    fr = list(S)
    while fr:
        x, y = fr.pop()
        P = (d0(x), d0(y))
        if dis(*P) and P not in S:
            S.add(P)
            fr.append(P)
    return S


def folded_levels():
    Z = set(DIS)
    levels = [Z]
    while Z:
        Z2 = unclose(binparents(Z)) & Z
        assert Z2 != Z, 'gfp not empty'
        Z = Z2
        levels.append(Z)
    return levels


def test_table_is_hnfaut():
    src = open(os.path.join(U, 'HnfAut.lean')).read()
    tab = rows_of(src[src.index('def tab'):src.index('-- END tab')])
    assert tab == [list(r) for r in G.TAB]


def test_gfp_sizes():
    assert len(DIS) == 1122
    assert [len(Z) for Z in folded_levels()] == [1122, 528, 78, 2, 0]


def test_unfolded_stalls_on_unary_fixed_points():
    Z = set(DIS)
    while True:
        un = {(d0(x), d0(y)) for (x, y) in Z if dis(d0(x), d0(y))}
        Z2 = (binparents(Z) | un) & Z
        if Z2 == Z:
            break
        Z = Z2
    assert Z == {(5, 10), (10, 5), (10, 23), (23, 10)}
    assert d0(5) == 5 and d0(10) == 10


def test_rk_is_dropout_level():
    levels = folded_levels()
    for (x, y) in DIS:
        assert RK[x][y] == max(k for k, Z in enumerate(levels) if (x, y) in Z)
    assert len(RK) == 35 and all(len(r) == 35 for r in RK)


def test_certificate_unfolded():
    R = lambda x, y: RK[x][y]
    for (x, y) in DIS:
        assert R(x, y) <= 3
        if dis(d0(x), d0(y)):
            assert R(x, y) <= R(d0(x), d0(y))
        for l in range(N):
            for P in ((d(d0(x), l), d(d0(y), l)), (d(d0(l), x), d(d0(l), y))):
                if dis(*P):
                    assert R(x, y) + 1 <= R(*P)
        A, C = d0(x), d0(y)
        rx = R(x, y)
        for (l, m) in DIS:
            P = (d(A, l), d(C, m))
            if dis(*P):
                assert min(rx, R(l, m)) + 1 <= R(*P)


def test_certificate_class_folding():
    assert all(c < 6 for c in CLS) and len(CLS) == 35 and all(r < 35 for r in REP)
    for x in range(N):
        for l in range(N):
            assert d(d0(x), l) == d(d0(x), REP[CLS[l]])
    for (l, m) in DIS:
        assert RK[l][m] <= SIG[CLS[l]][CLS[m]]
    assert len(SIG) == 6 and all(len(r) == 6 for r in SIG)


def test_pins():
    audit = open(os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    for n in ('C91.c91', 'C91.states_eq_of_bisim', 'C91.lit_hnf1', 'C91.HnfBisim.witness', 'C91.bisim_R2',
              'C91.eqCheck_ok', 'C91.dCheck_ok', 'C92.no_Tinf_conv', 'C92.champT_KTD5'):
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(n), re.escape(n)), audit)
        assert m, n
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}
    for f in ('C91.lean', 'C92.lean', 'Nest.lean', 'NotC82.lean'):
        src = open(os.path.join(U, f)).read()
        assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit)\b', src), f
