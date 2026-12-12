# Stage 488 tests: the generator of Universality/C0Family2.lean (word-set families O, D, W) and of the autNP block of
# Universality/NPLift.lean (probes/stage488_c0gen2.py).
#
# * regeneration is byte-identical with the blocks on disk and independent of PYTHONHASHSEED;
# * the emitted literals re-parse to automata passing TreeAut.lean's Boolean checks (closedS, reachClosed);
# * C0Family2.wok / C0Family.ok are re-implemented on the re-parsed literals with the LEAN word convention (outermost
#   step first): every star collection covers its base and is closed under every word of its set; the top collection
#   is separated (sepR), and for NP every top pair has a separated state pair with both states outside Pre (sepNP);
# * direct runs separate family members (words unrolled 0 .. 4); stage447_sep.check accepts every census pair of
#   O / D / W, a (t, t) control is rejected;
# * NP: the recorded head steps, replayed with the wrapper w opaque, end in apps (prefix) rest; on concrete towers
#   S^k z (k = 1 .. 6) the replay gives the same term, and the prefix pair is separated outside Pre;
# * census: all 50 strings are distinct, side 2 is the twin swap, and the classification is G 15, P 8, T 7, H 6,
#   O 3, D 1, W 5, NP 5 (Stage 487's 36 plus the 14 it left).
import ast
import os
import re
import subprocess
import sys

import pytest

import stage447_sep as P
import stage473_famgen as F
import stage487_c0gen as C
import stage488_c0gen2 as G

HERE = os.path.dirname(os.path.abspath(__file__))


@pytest.fixture(scope='module')
def ds():
    return {tag: G.build(tag) for tag in G.FAMS}


@pytest.fixture(scope='module')
def dnp():
    return G.np_build()


@pytest.fixture(scope='module')
def cls():
    return G.classify()


def test_blocks_on_disk_match(ds, dnp, cls):
    for tag in G.FAMS:
        assert G.block_on_disk(G.OUT2, tag) == G.emit_fam(ds[tag], cls), tag
    assert G.block_on_disk(G.OUTNP, 'NP') == G.emit_np(dnp)


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage488_c0gen2.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.begin('NP') in outs[0]


def test_sizes(ds, dnp):
    got = {tag: (d.n, len(d.trip), len(d.reach), [len(X) for X in d.colls]) for tag, d in ds.items()}
    assert got == {'O': (225, 667, 351, [2, 2, 2, 7, 95]), 'D': (145, 605, 843, [2, 2, 3, 2, 51]),
                   'W': (347, 1505, 2717, [8, 4, 3, 3, 2, 104])}
    assert (dnp.n, len(dnp.trip), len(dnp.reach), len(dnp.top)) == (137, 828, 1115, 14)


def test_reparsed_blocks_pass_lean_checks(ds, dnp, cls):
    for tag, d in ds.items():
        sv, T, R = G.reparse(tag, G.emit_fam(d, cls))
        assert sv == 0 and sorted(R) == d.reach
        nconf, bad = F.closedS(sv, T)
        assert nconf > 0 and bad == 0, tag
        assert F.reachClosed(sv, T, R) == 0, tag
    sv, T, R = G.reparse('NP', G.emit_np(dnp))
    nconf, bad = F.closedS(sv, T)
    assert sv == 0 and nconf > 0 and bad == 0 and F.reachClosed(sv, T, R) == 0


def test_lean_word_convention():
    assert G.lean_word((G.LS, G.RS)) == [(False, P.S), (True, P.S)]
    assert G.ap_word((G.LS, G.RS), 'x') == ((P.S, 'x'), P.S)
    assert G.peel(((P.S, 'x'), P.S), (G.LS, G.RS)) == 'x'


def _runs_of(sv, T):
    memo = {}

    def runs(t):
        if t == P.S:
            return frozenset((sv,))
        r = memo.get(t)
        if r is None:
            A, B = runs(t[0]), runs(t[1])
            r = memo[t] = frozenset(x for a in A for (b, x) in (T[a] if a < len(T) else ()) if b in B)
        return r
    return runs


def _ap(T, A, B):
    return frozenset(r for a in A for (b, r) in (T[a] if a < len(T) else ()) if b in B)


def _lean_wordP(T, runs, w, p):
    """C0Family2.wordP with a Lean word (outermost step first): the LAST step is applied first"""
    a, b = p
    for left, g in reversed(w):
        G_ = runs(g)
        a, b = (_ap(T, G_, a), _ap(T, G_, b)) if left else (_ap(T, a, G_), _ap(T, b, G_))
    return (a, b)


def _colls(text, tag, n):
    out = []
    for i in range(1, n + 1):
        m = re.search(r'def fam%s_C%d : List \(List Nat × List Nat\) := (\[.*\])\n' % (tag, i), text)
        out.append({tuple(map(frozenset, p)) for p in ast.literal_eval(m.group(1))})
    return out


def test_wok_on_reparsed_literal(ds, cls):
    """C0Family2.wok, re-implemented on the emitted literals with Lean words: bases covered, every word closed,
    top separated"""
    for tag, d in ds.items():
        text = G.emit_fam(d, cls)
        sv, T, R = G.reparse(tag, text)
        stars = iter(_colls(text, tag, len(d.colls)))
        runs = _runs_of(sv, T)

        def coll(e):
            k = e[0]
            if k == 'leaf':
                return {(runs(e[1]), runs(e[2]))}
            if k == 'app':
                Fc, Xc = coll(e[1]), coll(e[2])
                return {(_ap(T, a, c), _ap(T, b, dd)) for (a, b) in Fc for (c, dd) in Xc}
            if k == 'alt':
                out = set(coll(e[1]))
                for x in e[2]:
                    out |= coll(x)
                return out
            base = coll(e[2])
            X = next(stars)
            assert base <= X, tag
            for w in e[1]:
                lw = G.lean_word(w)
                assert all(_lean_wordP(T, runs, lw, p) in X for p in X), (tag, w)
            return X
        top = coll(G.fam_expr(tag))
        Rs = set(R)
        assert all(any((x, y) not in Rs for x in a for y in b) for (a, b) in top), tag


def test_members_separated_directly(ds):
    for tag, d in ds.items():
        e = G.fam_expr(tag)
        runs = C.runs_fn(d.rows, d.sv)
        Rs = set(d.reach)
        n = 0
        for t, u in G.unroll(e, G.SEED_U + 1 if tag != 'O' else G.SEED_U):
            assert any((a, b) not in Rs for a in runs(t) for b in runs(u)), (tag, P.show(t))
            n += 1
        assert n > 1000, tag


def _cert(d, t, u, tag):
    runs = C.runs_fn(d.rows, d.sv)
    Rs = set(d.reach)
    q1, q2 = min((x, y) for x in runs(t) for y in runs(u) if (x, y) not in Rs)
    return P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage488' + tag, d.n)


def test_census_classification(cls):
    pairs = G.census_pairs()
    assert len(pairs) == 50 and len(set(pairs)) == 50
    assert all(u == C.twin_swap(t) and t != u for t, u in pairs)
    counts = {c: cls.count(c) for c in set(cls)}
    assert counts == {'G': 15, 'P': 8, 'T': 7, 'H': 6, 'O': 3, 'D': 1, 'W': 5, 'NP:A': 1, 'NP:B': 1, 'NP:C': 1,
                      'NP:D': 1, 'NP:E': 1}
    # Stage 487's census rows are among the 50 and are exactly the G / P / T / H ones
    old = {s for s, _ in C.CENSUS[:C.N_CENSUS50]} | {s for tag in C.EXT for s in C.CENSUS_EXT[tag][:C.N_CENSUS50_EXT[tag]]}
    assert old == {s for s, c in zip(G.CENSUS50, cls) if c in ('G', 'P', 'T', 'H')}
    # R43's five root-NP-lift rows are the five NP shapes
    np_rows = {s for s, c in zip(G.CENSUS50, cls) if c.startswith('NP')}
    assert np_rows == {G.CENSUS50[i] for i in (1, 26, 34, 39, 44)}


def test_census_new_families_stage447(ds, cls):
    for (t, u), c in zip(G.census_pairs(), cls):
        if c in G.FAMS:
            d = ds[c]
            assert G.is_mem(G.fam_expr(c), t, u)
            assert P.check(_cert(d, t, u, c), t, u) is True, P.show(t)


def test_control_rejected(ds):
    d = ds['W']
    t = G.census_pairs()[4][0]
    q = min(C.runs_fn(d.rows, d.sv)(t))
    cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q, q, (), (), 'stage488W', d.n)
    assert P.check(cert, t, t) is not True


def _replay(paths, t):
    for p in paths:
        s = t
        stack = []
        for _ in p:
            stack.append(s[1])
            s = s[0]
        (((s0, f), g), x) = s
        assert s0 == P.S
        s = ((f, x), (g, x))
        for y in reversed(stack):
            s = (s, y)
        t = s
    return t


def test_np_symbolic_and_concrete(dnp):
    Rs = set(dnp.reach)
    PR = G.pre_states(dnp)
    runs = C.runs_fn(dnp.rows, dnp.sv)
    for tag, shape in G.np_shapes().items():
        paths, pre, rest = G.np_split(tag)
        assert _replay(paths, shape) == G._apps(pre, rest), tag
        for k in range(1, 7):
            w1, w2 = C.tower(k, G.Z1), C.tower(k, G.Z2)
            t1, t2 = G.subst(shape, G.WV, w1), G.subst(shape, G.WV, w2)
            p1, p2 = G.subst(pre, G.WV, w1), G.subst(pre, G.WV, w2)
            assert _replay(paths, t1) == G._apps(p1, [G.subst(x, G.WV, w1) for x in rest])
            assert any((a, b) not in Rs and a not in PR and b not in PR for a in runs(p1) for b in runs(p2)), (tag, k)


def test_np_sepNP_on_reparsed_literal(dnp):
    """C0Family.ok and NPLift.sepNP for npE, re-implemented on the emitted literal"""
    text = G.emit_np(dnp)
    sv, T, R = G.reparse('NP', text)
    m = re.search(r'def npW_C : List \(List Nat × List Nat\) := (\[.*\])\n', text)
    X = {tuple(map(frozenset, p)) for p in ast.literal_eval(m.group(1))}
    runs = _runs_of(sv, T)
    s = runs(P.S)
    base = {(runs(C.tower(G.NP_LO, G.Z1)), runs(C.tower(G.NP_LO, G.Z2)))}
    assert base <= X and all((_ap(T, s, a), _ap(T, s, b)) in X for (a, b) in X)
    T2 = runs(G.T2)

    def wT(A):
        return {(_ap(T, a, T2), _ap(T, b, T2)) for (a, b) in A}

    def app2(A, B):
        return {(_ap(T, a, c), _ap(T, b, d)) for (a, b) in A for (c, d) in B}
    one = lambda r: {(r, r)}
    SP = one(s)
    pA = app2(wT(X), app2(app2(SP, one(T2)), wT(X)))
    pB = app2(wT(X), app2(app2(SP, X), one(T2)))
    pE = app2(app2(wT(X), SP), app2(app2(wT(X), app2(one(T2), wT(X))), SP))
    p2 = {r for (b, r) in T[sv]}
    pre = {sv} | p2 | {r for a in p2 for (b, r) in T[a]}
    Rs = set(R)
    for top in (pA, pB, pE):
        assert all(any((x, y) not in Rs and x not in pre and y not in pre for x in a for y in b) for (a, b) in top)
