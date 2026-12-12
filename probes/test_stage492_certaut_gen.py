# Stage 492 tests: the generator of the certaut block of Universality/CertAut.lean (probes/stage492_certaut_gen.py).
#
# * regeneration is byte-identical with the block on disk and independent of PYTHONHASHSEED;
# * sizes: 1,004 context functions, 40 M states, 42 reachable (H, sigma) pairs, the applied-hole closure, 97 contexts
#   (P1 69, P2 14, P4 14, as R47 reports);
# * the embedded H equals Stage 491's hyp_b8.json when that untracked file is present, and every learned
#   representative runs to its own state;
# * the Lean checks (M_check, goodCheck, hCheck, rtripCheck, rtripAcc) re-implemented on the RE-PARSED block;
# * semantics: on random marked terms with up to 8 holes, the M value's acceptance is R47's Acc = AND over hole
#   occurrences o of [H(t^o) = 4] (other holes replaced by explicit pure terms in H state 10), and its sigma
#   component is the H state of the omega-substituted term; random marked S-step walks keep the M value;
# * the 55 R_Y-normal classes (re-parsed) are closed and every holed class is rejected; random R_Y-normal terms
#   fall in them;
# * the 97 deep-equal contexts are H-rejected one-hole contexts (67 distinct).
import hashlib
import json
import os
import random
import re
import subprocess
import sys

import pytest

import stage492_certaut_gen as G

HERE = os.path.dirname(os.path.abspath(__file__))
HYP = os.path.join(HERE, 'prototypes', 'stage491', 'out', 'hyp_b8.json')
F47TXT = os.path.join(HERE, 'prototypes', 'stage486', 'f47.txt')
# provenance digests (review M1): the untracked source files, and canonical digests of the embedded copies
HYP_SHA = '2613f653b196b29a0a6686437821cd4cfb17e9e4b034b005a9e72a9aa4d0804c'
F47_SHA = '4b062eeae4df747e2e91ad11617354dfeb5c3b0d31a1f2200387829c45cdf73a'
H_CANON_SHA = '77690a6a8f68515ee9a56d40d4a150209192367fb9f6923bdc604ada1eabd14d'
F47_CANON_SHA = 'c32d5df4c58f449e4f02c071c8145024a9ff26844fb78309ac99b6a642424ec7'


def sha(b):
    return hashlib.sha256(b).hexdigest()


def h_canon(d, sorts):
    return sha(json.dumps([sorted([i, j, k] for (i, j), k in d.items()), list(sorts), [G.ACCEPT]]).encode())


@pytest.fixture(scope='module')
def b():
    return G.build()


@pytest.fixture(scope='module')
def deq():
    return G.deq_pairs()


@pytest.fixture(scope='module')
def lean(b, deq):
    """the tables re-parsed from the block on disk"""
    blk = G.block_on_disk()

    def nats(name):
        m = re.search(r'def %s : List Nat := \[(.*?)\]' % name, blk, re.S)
        return [int(x) for x in m.group(1).replace(',', ' ').split()]

    def nat(name):
        return int(re.search(r'def %s : Nat := (\d+)' % name, blk).group(1))
    mn = re.search(r'def nfcls : List \(Nat × Nat × Bool\) := \[(.*?)\]', blk, re.S)
    nfcls = [(int(a), int(s), h == 'true') for a, s, h in re.findall(r'\((\d+), (\d+), (true|false)\)', mn.group(1))]
    m = re.search(r'def rtrip : List \(Nat × Nat × Nat\) := \[(.*?)\]', blk, re.S)
    rtrip = [tuple(int(v) for v in t) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', m.group(1))]

    def ent(row, j):
        return (row >> (6 * j)) % 64
    hr, mr = nats('hrows'), nats('mrows')
    return dict(hd=lambda a, c: ent(hr[a], c), md=lambda a, c: ent(mr[a], c), nh=len(hr), nm=len(mr),
                hsort=lambda q: (nat('hsortMask') >> q) % 2, macc=lambda x: (nat('maccMask') >> x) % 2 == 1,
                mgood=lambda x: (nat('mgoodMask') >> x) % 2 == 1, rtrip=rtrip, nfcls=nfcls)


def test_block_on_disk_matches(b, deq):
    assert G.block_on_disk() == G.emit(b, deq)


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage492_certaut_gen.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.BEGIN in outs[0]


def test_sizes(b, deq):
    assert (len(b.F), b.N, len(b.rtrip), len(b.good)) == (1004, 40, 42, 8)
    assert len({t[2] for t in b.rtrip}) == 40          # every M state is the value of a term with <= 1 hole
    cls = {}
    for src, k, _ in deq:
        cls[k] = cls.get(k, 0) + 1
    assert len(deq) == 97 and cls == {'P1': 69, 'P2': 14, 'P4': 14}


def test_h_matches_stage491():
    d = G.h_table()
    assert len(d) == 560
    for q, r in enumerate(G.H_REPS):
        assert G.h_run(d, G.parse_prefix(r)) == q
    assert h_canon(d, G.H_SORTS) == H_CANON_SHA
    assert sha('\n'.join(a + ' | ' + c for a, c in G.F47).encode()) == F47_CANON_SHA
    if os.path.exists(F47TXT):
        assert sha(open(F47TXT, 'rb').read()) == F47_SHA
        assert [tuple(x.strip() for x in l.split('|')[:2]) for l in open(F47TXT)] == list(G.F47)
    if not os.path.exists(HYP):
        pytest.skip('untracked hyp_b8.json absent (embedded digests checked above)')
    assert sha(open(HYP, 'rb').read()) == HYP_SHA
    h = json.load(open(HYP))
    assert h_canon({(i, j): k for i, j, k in h['delta']}, h['sorts']) == H_CANON_SHA
    assert {(i, j): k for i, j, k in h['delta']} == d
    assert tuple(h['sorts']) == G.H_SORTS and h['reps'] == list(G.H_REPS)
    assert [q for q, a in enumerate(h['acc']) if a] == [G.ACCEPT]


def test_lean_checks_on_reparsed_block(lean):
    md, hd, hs, N = lean['md'], lean['hd'], lean['hsort'], lean['nm']
    assert N == 40 and lean['nh'] == 39
    assert all(md(x, y) < N for x in range(N) for y in range(N))
    assert all(md(md(md(0, x), y), z) == md(md(x, z), md(y, z))
               for x in range(N) for y in range(N) for z in range(N))
    good, acc = lean['mgood'], lean['macc']
    assert good(0)
    assert all(not good(x) or (good(md(1, x)) and acc(x)) for x in range(N))
    assert all(not good(a) or not good(c) or good(md(a, c)) for a in range(N) for c in range(N))
    for a in range(39):
        for c in range(39):
            if hs(a) + hs(c) <= 1:
                assert hd(a, c) < 39 and hs(hd(a, c)) == hs(a) + hs(c)
            else:
                assert hd(a, c) == G.UNDEF
    R = set(lean['rtrip'])
    assert (0, 0, 0) in R and (1, 10, 1) in R
    for p in R:
        assert acc(p[2]) == (hs(p[0]) == 0 or p[0] == G.ACCEPT)
        for p2 in R:
            if hs(p[0]) + hs(p2[0]) <= 1:
                assert (hd(p[0], p2[0]), hd(p[1], p2[1]), md(p[2], p2[2])) in R


def rand_term(rng, leaves, ph):
    if leaves == 1:
        return G.Y if rng.random() < ph else G.S
    k = rng.randint(1, leaves - 1)
    return (rand_term(rng, k, ph), rand_term(rng, leaves - k, ph))


def mval(md, t):
    if t == G.S:
        return 0
    if t == G.Y:
        return 1
    return md(mval(md, t[0]), mval(md, t[1]))


def occurrences(t, path=()):
    if t == G.Y:
        yield path
    elif isinstance(t, tuple):
        yield from occurrences(t[0], path + (0,))
        yield from occurrences(t[1], path + (1,))


def track(t, o, omega, path=()):
    """keep the hole at path o, replace every other hole by omega"""
    if t == G.Y:
        return G.Y if path == o else omega
    if isinstance(t, tuple):
        return (track(t[0], o, omega, path + (0,)), track(t[1], o, omega, path + (1,)))
    return t


OMEGAS = ('S (S S) S', 'S (S S S) S (S S S)', 'S (S S) S (S (S S) S)')


def test_semantics_acc_is_and_over_occurrences(b, lean):
    d = G.h_table()
    rng = random.Random(492)
    omegas = [G.parse(s) for s in OMEGAS]
    assert all(G.h_run(d, w) == G.OMEGA_STATE for w in omegas)
    sig = {i: s[0] for i, s in enumerate(b.states)}
    nmulti = 0
    nbig = 0
    for _ in range(4000):
        t = rand_term(rng, rng.randint(1, 24), rng.choice((0.1, 0.25, 0.4)))
        occ = list(occurrences(t))
        if len(occ) > 8:
            continue
        nmulti += len(occ) >= 2
        nbig += len(occ) >= 5
        m = mval(lean['md'], t)
        for w in omegas:
            assert G.h_run(d, G.subst_y(t, w)) == sig[m]
            want = all(G.h_run(d, track(t, o, w)) == G.ACCEPT for o in occ)
            assert lean['macc'](m) == want, G.show(t)
    assert nmulti > 1000 and nbig > 300


def s_steps(t):
    """all one-step marked S reducts"""
    if not isinstance(t, tuple):
        return []
    out = []
    f, x = t
    if isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == G.S:
        a, bb = f[0][1], f[1]
        out.append(((a, x), (bb, x)))
    out += [(f2, x) for f2 in s_steps(f)]
    out += [(f, x2) for x2 in s_steps(x)]
    return out


def ah(t):
    if t == G.Y:
        return False
    if not isinstance(t, tuple):
        return True
    return (t[0] == G.Y or ah(t[0])) and ah(t[1])


def test_random_walks_keep_value(lean):
    md = lean['md']
    rng = random.Random(4920)
    steps = 0
    for _ in range(5000):
        t = rand_term(rng, rng.randint(3, 14), 0.2)
        v = mval(md, t)
        for _ in range(25):
            if G.holes(t) > 40 or len(G.show(t)) > 3000:
                break
            r = s_steps(t)
            if not r:
                break
            t = rng.choice(r)
            steps += 1
            assert mval(md, t) == v
            if ah(t):
                assert lean['macc'](v)
    assert steps > 8000


def test_deq_contexts_rejected(deq, lean):
    d = G.h_table()
    for src, k, c in deq:
        assert G.holes(c) == 1 and G.h_run(d, c) != G.ACCEPT
        assert not lean['macc'](mval(lean['md'], c))
    assert len({G.show(c) for _, _, c in deq}) == 67


def ynormal(t):
    """no S redex and no applied hole (Certify.ynormal)"""
    if not isinstance(t, tuple):
        return True
    f, x = t
    s2 = isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == G.S
    return f != G.Y and not s2 and ynormal(f) and ynormal(x)


def shp(t):
    if t == G.Y:
        return 0
    if t == G.S:
        return 1
    return G.shp_app(shp(t[0]))


def test_nfcls_check_on_reparsed_block(lean):
    md, acc, NF = lean['md'], lean['macc'], set(lean['nfcls'])
    assert len(NF) == 55 and sum(1 for p in NF if p[2]) == 46
    assert (1, 0, True) in NF and (0, 1, False) in NF
    for p in NF:
        assert not (p[2] and acc(p[0]))
        if p[1] in (0, 3):
            continue
        for q in NF:
            assert (md(p[0], q[0]), G.shp_app(p[1]), p[2] or q[2]) in NF


def test_random_ynormal_terms_in_classes(lean):
    rng = random.Random(4921)
    seen = 0
    for _ in range(20000):
        t = rand_term(rng, rng.randint(1, 14), 0.3)
        if not ynormal(t):
            continue
        seen += 1
        c = (mval(lean['md'], t), shp(t), G.holes(t) > 0)
        assert c in set(lean['nfcls'])
        if c[2]:
            assert not lean['macc'](c[0])
    assert seen > 500
