# Stage 487 tests: the generator of Universality/C0Family.lean (probes/stage487_c0gen.py).
#
# The five-parameter C0 family G(n, k, j, m, a)[z] = S^a (S^n (S^k z) (S^j S) S^m) (n >= 3, k >= 2, j >= 2), P1 twins.
# ONE family-GF automaton (`TreeAut.autG`, 61 states) with an exact run-set abstraction (pair-family expression famG,
# five stars with layer-closed collections C1 .. C5):
# * regeneration is byte-identical with the block on disk, and independent of PYTHONHASHSEED;
# * the emitted literal re-parses to an automaton passing TreeAut.lean's Boolean checks (closedS, reachClosed);
# * every star collection contains its base collection and is closed under its layer (independent re-implementation
#   on the re-parsed literal); every pair of the top collection has a state pair outside reach;
# * direct runs separate every member with parameters below 9, and stage447_sep.check accepts autG on members,
#   on the C30 pair and on every listed census pair; a (t, t) control is rejected;
# * the family contains C0[P1] (= TowerFamily's fam 3) and TowerFamily's whole slice; the 25 listed census / known
#   strings are family members.
import ast
import itertools
import os
import re
import subprocess
import sys

import pytest

import stage447_sep as P
import stage473_famgen as F
import stage487_c0gen as G

HERE = os.path.dirname(os.path.abspath(__file__))


@pytest.fixture(scope='module')
def d():
    return G.build()


def test_family_definitions():
    z1, z2 = G.Z1, G.Z2
    assert G.G(3, 3, 2, 0, 0, z1) == P.parse('S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))')
    assert G.G(3, 3, 2, 0, 0, z2) == P.parse('S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))')
    for k in range(2, 9):
        assert G.G(3, k, 2, 0, 0, z1) == F.fam(k, z1) and G.G(3, k, 2, 0, 0, z2) == F.fam(k, z2)
    assert G.G(4, 2, 3, 1, 1, z1) == P.parse('S (S S S S (S (S (S (S (S S) S) (S S S)))) (S (S (S S))) S)')


def test_block_on_disk_matches(d):
    assert G.block_on_disk() == G.emit(d)


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage487_c0gen.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.BEGIN in outs[0]


def test_sizes(d):
    assert (d.n, len(d.trip), len(d.reach)) == (61, 243, 171)
    assert [len(C) for C in d.colls] == [2, 2, 2, 3, 9] and d.top == d.colls[-1]


def test_reparsed_block_passes_lean_checks(d):
    sv, T, R = G.reparse(G.emit(d))
    assert sv == d.sv == 0 and sorted(R) == d.reach
    nconf, bad = G.closedS(sv, T)
    assert nconf > 0 and bad == 0
    assert G.reachClosed(sv, T, R) == 0


def _lean_colls(text):
    out = []
    for i in range(1, 6):
        m = re.search(r'def famG_C%d : List \(List Nat × List Nat\) := (\[.*\])\n' % i, text)
        out.append([tuple(map(frozenset, p)) for p in ast.literal_eval(m.group(1))])
    return out


def test_collections_closed_on_reparsed_literal(d):
    """C0Family.ok, re-implemented on the emitted literal: bases covered, layers closed, top separated"""
    text = G.emit(d)
    sv, T, R = G.reparse(text)
    C1, C2, C3, C4, C5 = _lean_colls(text)

    def runs(t):
        if t == P.S:
            return frozenset((sv,))
        A, B = runs(t[0]), runs(t[1])
        return frozenset(r for a in A for (b, r) in (T[a] if a < len(T) else ()) if b in B)

    def ap(A, B):
        return frozenset(r for a in A for (b, r) in (T[a] if a < len(T) else ()) if b in B)

    def app_coll(Fc, Xc):
        return {(ap(a, c), ap(b, dd)) for (a, b) in Fc for (c, dd) in Xc}

    s = runs(P.S)
    leaf = lambda t, u: {(runs(t), runs(u))}
    lay_l = lambda C: all((ap(s, a), ap(s, b)) in set(C) for (a, b) in C)
    lay_r = lambda C: all((ap(a, s), ap(b, s)) in set(C) for (a, b) in C)
    assert leaf(G.chain(3), G.chain(3)) <= set(C1) and lay_r(C1)
    assert leaf(G.tower(2, G.Z1), G.tower(2, G.Z2)) <= set(C2) and lay_l(C2)
    assert leaf(G.tower(2, P.S), G.tower(2, P.S)) <= set(C3) and lay_l(C3)
    assert app_coll(app_coll(C1, C2), C3) <= set(C4) and lay_r(C4)
    assert set(C4) <= set(C5) and lay_l(C5)
    Rs = set(R)
    assert all(any((x, y) not in Rs for x in a for y in b) for (a, b) in C5)


def test_separates_members_directly(d):
    for p in itertools.product(range(3, 9), range(2, 9), range(2, 9), range(0, 6), range(0, 6)):
        assert G.member_sep(d, p), p


def _cert_check(d, t, u):
    runs = G.runs_fn(d.rows, d.sv)
    Rs = set(d.reach)
    q1, q2 = min((x, y) for x in runs(t) for y in runs(u) if (x, y) not in Rs)
    cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage487', d.n)
    return P.check(cert, t, u)


def test_stage447_check_accepts(d):
    for p in [(3, 3, 2, 0, 0), (3, 2, 2, 0, 0), (7, 9, 5, 4, 3), (4, 2, 6, 0, 5)]:
        assert _cert_check(d, G.G(*p, G.Z1), G.G(*p, G.Z2)) is True, p


def test_census_members_and_checks(d):
    assert len(G.CENSUS) == 25 and G.N_CENSUS50 == 15
    assert len({p for _, p in G.CENSUS}) == 25
    for s, p in G.CENSUS:
        assert p[0] >= 3 and p[1] >= 2 and p[2] >= 2
        t = P.parse(s)
        assert t == G.G(*p, G.Z1)
        assert _cert_check(d, t, G.G(*p, G.Z2)) is True, s
    assert ('S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))', (3, 3, 2, 0, 0)) in G.CENSUS


def test_control_rejected(d):
    t = G.G(3, 3, 2, 0, 0, G.Z1)
    q = min(G.runs_fn(d.rows, d.sv)(t))
    cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q, q, (), (), 'stage487', d.n)
    assert P.check(cert, t, t) is not True


# --- the extended families P, T, H ------------------------------------------------------------------------------
@pytest.fixture(scope='module')
def ds():
    return {tag: G.ext_build(tag) for tag in G.EXT}


def test_ext_blocks_on_disk_match(ds):
    for tag in G.EXT:
        assert G.ext_block_on_disk(tag) == G.ext_emit(tag, ds[tag]), tag


def test_ext_sizes(ds):
    got = {tag: (d.n, len(d.trip), len(d.reach), [len(C) for C in d.colls]) for tag, d in ds.items()}
    assert got == {'P': (224, 876, 2604, [2, 3, 2, 20, 60]), 'T': (293, 1569, 2047, [2, 2, 3, 24, 72]),
                   'H': (80, 392, 606, [2, 2, 1, 2, 9])}


def test_ext_reparsed_blocks_pass_lean_checks(ds):
    for tag, d in ds.items():
        sv, T, R = G.ext_reparse(tag, G.ext_emit(tag, d))
        assert sv == 0 and sorted(R) == d.reach
        nconf, bad = G.closedS(sv, T)
        assert nconf > 0 and bad == 0, tag
        assert G.reachClosed(sv, T, R) == 0, tag


def test_ext_members_separated(ds):
    for tag, d in ds.items():
        runs = G.runs_fn(d.rows, d.sv)
        Rs = set(d.reach)
        for t, u in dict.fromkeys(G.unroll(G.ext_expr(tag), G.SEED_U + 2)):
            assert G.is_mem(G.ext_expr(tag), t, u)
            assert any((a, b) not in Rs for a in runs(t) for b in runs(u)), (tag, P.show(t))


def test_ext_census(ds):
    fr50 = {tag: G.CENSUS_EXT[tag][:G.N_CENSUS50_EXT[tag]] for tag in G.EXT}
    assert sum(len(v) for v in fr50.values()) == 21 and G.N_CENSUS50 + 21 == 36
    allc = [s for s, _ in G.CENSUS[:G.N_CENSUS50]] + [s for v in fr50.values() for s in v]
    assert len(set(allc)) == 36
    for tag, d in ds.items():
        e = G.ext_expr(tag)
        for s in G.CENSUS_EXT[tag]:
            t = P.parse(s)
            u = G.twin_swap(t)
            assert t != u and G.is_mem(e, t, u), (tag, s)
            runs = G.runs_fn(d.rows, d.sv)
            Rs = set(d.reach)
            q1, q2 = min((x, y) for x in runs(t) for y in runs(u) if (x, y) not in Rs)
            cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage487' + tag, d.n)
            assert P.check(cert, t, u) is True, (tag, s)


def test_ext_h_trailing_s_not_claimed(ds):
    """R43's NP-lift pair S (S S S) (S (S (S z))) (S (S S)) S is not a family-H member (no trailing star in H)"""
    t = P.parse('S (S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S')
    assert not G.is_mem(G.ext_expr('H'), t, G.twin_swap(t))


def test_lean_term_rendering():
    assert G.lean_term(P.parse('S S (S S)')) == 'app (app S S) (app S S)'
    assert G.lean_term(P.parse('S (S S) S')) == 'app (app S (app S S)) S'


def test_ext_collections_closed_on_reparsed_literal(ds):
    """C0Family.ok for P / T / H, re-implemented on the emitted literal: every star's collection covers its base
    collection and is closed under its layer; the top collection is separated"""
    for tag, d in ds.items():
        text = G.ext_emit(tag, d)
        sv, T, R = G.ext_reparse(tag, text)
        Cs = []
        for i in range(1, 6):
            m = re.search(r'def fam%s_C%d : List \(List Nat × List Nat\) := (\[.*\])\n' % (tag, i), text)
            Cs.append({tuple(map(frozenset, p)) for p in ast.literal_eval(m.group(1))})

        def runs(t):
            if t == P.S:
                return frozenset((sv,))
            A, B = runs(t[0]), runs(t[1])
            return frozenset(r for a in A for (b, r) in (T[a] if a < len(T) else ()) if b in B)

        def ap(A, B):
            return frozenset(r for a in A for (b, r) in (T[a] if a < len(T) else ()) if b in B)

        stars = iter(Cs)

        def coll(e):
            k = e[0]
            if k == 'leaf':
                return {(runs(e[1]), runs(e[2]))}
            if k == 'app':
                Fc, Xc = coll(e[1]), coll(e[2])
                return {(ap(a, c), ap(b, dd)) for (a, b) in Fc for (c, dd) in Xc}
            if k == 'alt':
                out = set(coll(e[1]))
                for x in e[2]:
                    out |= coll(x)
                return out
            base = coll(e[2])
            C = next(stars)
            g = runs(e[1])
            assert base <= C, tag
            if k == 'iterL':
                assert all((ap(g, a), ap(g, b)) in C for (a, b) in C), tag
            else:
                assert all((ap(a, g), ap(b, g)) in C for (a, b) in C), tag
            return C
        top = coll(G.ext_expr(tag))
        Rs = set(R)
        assert all(any((x, y) not in Rs for x in a for y in b) for (a, b) in top), tag
