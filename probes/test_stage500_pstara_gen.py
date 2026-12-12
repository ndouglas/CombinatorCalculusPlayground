# Stage 500 tests: the Python twin of SpineHole.pA (P*A) and the generator of the s500 block of
# Universality/SpineHoleInst.lean (probes/stage500_pstara_gen.py).
#
# * regeneration is byte-identical with the block on disk and independent of PYTHONHASHSEED;
# * the twin reproduces R51's reviewed P*A counts exactly: <= 11 leaves 70,652 H-rejected one-hole contexts, of which
#   53,718 / 53,843 / 53,760 in P*A for BEKW classes 24 / 23 / 25; <= 12 leaves 265,096 / 189,980 (class 24); no
#   H-accepted context is in P*A (the kernel's `inPStarA_rejected`);
# * with the untracked Stage 499 classifier present (provenance sha256 below), the twin agrees with R51's own `pstar3`
#   (regular variant) row by row on every one-hole context <= 9 leaves, all three classes;
# * structure: P (Stage 498's twin `in_p`) and P* (P*A without Lemma A) are inside P*A; spine-holed contexts are in P*;
#   44 of the 97 deep-equal rows are in P*A (P1 30, P2 7, P4 7), none in P*; the C30 context is in P*A only through
#   Lemma A's `S S u` node route;
# * mutations of the twin are rejected by the reference counts (<= 9 leaves, all classes): Transfer at any head,
#   Lemma N without BEKW 34, the `S u` case without its Transfer condition, the node route without anchoring, any
#   head passing EA down, the `S S u` nf route without BEKW 34.
import hashlib
import os
import subprocess
import sys

import pytest

import stage500_pstara_gen as G
import stage498_c43p_gen as G98

HERE = os.path.dirname(os.path.abspath(__file__))

# R51 / Stage 499 reference (reproduced by the independent review `scratchpad/s463/r51/count.py`)
R51_LE11 = {24: (70652, 53718), 23: (70652, 53843), 25: (70652, 53760)}
R51_LE12_P1 = (265096, 189980)
# per-size P*A counts at 9 leaves (12,870 contexts), = Stage 499's pstar3 (checked below when present)
REF9 = {24: 3143, 23: 3153, 25: 3146}


def _s499():
    """the untracked Stage 499 directory: here, or in the main checkout when run from a worktree"""
    cands = [os.path.join(HERE, 'prototypes', 'stage499')]
    try:
        common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'], cwd=HERE,
                                capture_output=True, text=True, check=True).stdout.strip()
        cands.append(os.path.join(os.path.dirname(common), 'probes', 'prototypes', 'stage499'))
    except (OSError, subprocess.CalledProcessError):
        pass
    for c in cands:
        if os.path.exists(os.path.join(c, 'pstar3.py')):
            return c
    return cands[0]


S499 = _s499()
# provenance digests of the untracked Stage 499 files (R51's P*A classifier and its tables)
SHA499 = {
    'pstar3.py': '3230b9877e59cc496ec1c6069f3278437a3826f4d630d74bf27c8c37c559b237',
    'pstar_b.py': '2ae0eb2af064927e012200333a95a0a8646a20a557d3aa47f32e2e38bb101b8f',
    'hyp_b8.json': '2613f653b196b29a0a6686437821cd4cfb17e9e4b034b005a9e72a9aa4d0804c',
    'bekw_lean.json': 'd8a5a5fbde89d211947c8c25f928616dd036c3ed0fdb162f76c22986bbb9952d',
}


def sha_file(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def counts(nmax, s):
    rej = inp = acc = 0
    for n in range(1, nmax + 1):
        for t in G.contexts(n):
            p = G.pA(s, t)
            if G.H(t) == G.ACC:
                acc += p
            else:
                rej += 1
                inp += p
    return rej, inp, acc


@pytest.fixture(autouse=True)
def fresh():
    G.clear_caches()
    yield
    G.clear_caches()


def test_block_on_disk_matches():
    assert G.block_on_disk() == G.emit(G.build())


def test_hashseed_independent():
    outs = []
    for seed in ('0', '1', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', 'stage500_pstara_gen.py', '--emit'], cwd=HERE, env=env,
                                   capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] == outs[2]


def test_block_values():
    res = G.build()
    assert len(res['deq_in']) == 44
    assert [res['deq_cls'].count(k) for k in (1, 2, 3, 4)] == [30, 7, 0, 7]
    assert res['slice_tot'] == [1, 2, 6, 20, 70, 252, 924, 3432]
    assert res['census_in'] == 31 and res['nf_in'] == 54


@pytest.mark.parametrize('s', [24, 23, 25])
def test_r51_counts_le11(s):
    rej, inp, acc = counts(11, s)
    assert (rej, inp) == R51_LE11[s]
    assert acc == 0


def test_r51_counts_le12_class24():
    rej, inp, acc = counts(12, 24)
    assert (rej, inp) == R51_LE12_P1
    assert acc == 0


def test_ref9():
    for s in (24, 23, 25):
        assert G.slice_counts(9, s)[-1][2] == REF9[s]


def _conv(t):
    return t if t in ('S', 'Y') else (_conv(t[1]), _conv(t[2]))


def test_agrees_with_stage499_pstar3():
    if not os.path.exists(os.path.join(S499, 'pstar3.py')):
        pytest.skip('untracked Stage 499 classifier not present')
    for name, digest in SHA499.items():
        assert sha_file(os.path.join(S499, name)) == digest, name
    sys.path.insert(0, S499)
    try:
        import pstar3 as P3
        import pstar_b as B
    finally:
        sys.path.remove(S499)
    assert P3.REGULAR
    for cls, s in (('P1', 24), ('P3', 23), ('P4', 25)):
        for n in range(1, 10):
            for t in G.contexts(n):
                assert G.pA(s, t) == (P3.ev3(_conv(t), B.YB[cls])[3] != '-'), (cls, t)


def p_star(s, t):
    """SpineHoleInst.pStar: P*A without the Lemma A disjunct"""
    if t == 'S':
        return False
    if t == 'Y':
        return True
    f, x = t[1], t[2]
    return ((G.countY(t) == 1 and G.live(G.H(t))) or (G.noC(f) and G.spineY(x))
            or (G.noC(f) and (G.H(f) != 10 or G.st(f) == 34) and p_star(s, x))
            or (G.noC(x) and p_star(s, f) and G.stG(s, f) == 34))


def test_structure_le9():
    for n in range(1, 10):
        for t in G.contexts(n):
            for s in (24, 23, 25):
                a = G.pA(s, t)
                if G98.in_p(t):
                    assert a
                if p_star(s, t):
                    assert a
                if G.spineY(t):
                    assert p_star(s, t)


def test_deq97():
    rows = G.lean_rows('SpineBottomData.lean', 'deq97', 2)
    assert not any(p_star(G.SIGMA[k], c) for (k, _, c) in rows)
    assert sum(G.pA(G.SIGMA[k], c) for (k, _, c) in rows) == 44


C30 = G.parse_lean_ctx('(.app (.app (.app (.app .S .S) .S) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))')


def test_c30_only_by_node_route(monkeypatch):
    assert G.pA(24, C30)
    orig = G.ea_head

    def no_node(s, rec, a, R, x):
        if a != 'S' and a[1] == G.SS and a not in (G.SS, G.SSS):
            return G.stG(s, G.app(R, x)) == 34 and (rec(R, x) or rec(G.app(a[2], R), x))
        return orig(s, rec, a, R, x)
    monkeypatch.setattr(G, 'ea_head', no_node)
    G.clear_caches()
    assert not G.pA(24, C30)


# --- mutations ------------------------------------------------------------------------------------------------------

def _pA_variant(transfer_any=False, n_any=False):
    def pA(s, t):
        if t == 'S':
            return False
        if t == 'Y':
            return True
        f, x = t[1], t[2]
        if G.countY(t) == 1 and G.live(G.H(t)):
            return True
        if G.noC(f) and G.spineY(x):
            return True
        if G.noC(f) and (transfer_any or G.H(f) != 10 or G.st(f) == 34) and pA(s, x):
            return True
        if G.noC(x) and pA(s, f) and (n_any or G.stG(s, f) == 34):
            return True
        return G.noC(x) and G.spineY(f) and G.ea(s, f, x)
    return pA


def _head_variant(kind):
    orig = G.ea_head

    def head(s, rec, a, R, x):
        if a != 'S' and a not in (G.SS, G.SSS):
            if kind == 'su_nocond' and a[1] == 'S':
                return rec(R, x)
            if kind == 'node_noanch' and a[1] == G.SS and (G.is_S(a[2]) or G.st(a[2]) == 34):
                return True
            if kind == 'nf_no34' and a[1] == G.SS and rec(R, x):
                return True
        return orig(s, rec, a, R, x)
    return head


MUTANTS = ['transfer_any', 'n_any', 'su_nocond', 'node_noanch', 'any_head', 'nf_no34']


@pytest.mark.parametrize('mut', MUTANTS)
def test_mutation_rejected(monkeypatch, mut):
    if mut in ('transfer_any', 'n_any'):
        monkeypatch.setattr(G, 'pA', _pA_variant(**{mut: True}))
    elif mut == 'any_head':
        orig = G.ea_step
        monkeypatch.setattr(G, 'ea_step', lambda s, rec, t, x: orig(s, rec, t, x) or
                            (t not in ('S', 'Y') and rec(t[2], x)))
    else:
        monkeypatch.setattr(G, 'ea_head', _head_variant(mut))
    G.clear_caches()
    got = {s: G.slice_counts(9, s)[-1][2] for s in (24, 23, 25)}
    assert got != REF9
