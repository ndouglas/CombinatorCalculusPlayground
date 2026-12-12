# Stage 498 tests: the generator of the c43pdata block of Universality/C43PData.lean (probes/stage498_c43p_gen.py) and
# the Python twin of the stratum P (`C43P.inPT`).
#
# * regeneration is byte-identical with the block on disk and independent of PYTHONHASHSEED;
# * the 34 reachable pairs equal C45Check.lean's `PAIRS`; LIVE = sort-1 states minus 4 and 11;
# * the obligation list: 378 obligations, 1,401 proof tokens (R50 §3.3); with the untracked Stage 497 files present
#   (provenance sha256 below), the proof trees are R50's `E_proofs.json` token for token;
# * every proof token list RE-PARSED from the block on disk is accepted by the Python twin of the Lean checker, and
#   the roots are exactly the obligations; (T2) facts hold;
# * mutations are rejected: every dropped token; T declared dead (state 11) in every root; hnfU <-> hnfC swapped;
#   split index shifted;
# * the stratum P: the counting DP reproduces R50 §5 / the review's automaton exactly (<= 12 leaves: 265,096 H-rejected
#   one-hole contexts, 108,575 in P; 13 leaves: 738,191 / 262,995), and no H-accepted context is in P (the kernel's
#   `inP_rejected`); the twin `in_p` agrees with the DP on all contexts <= 7 leaves and gives the kernel counts on the
#   repo's lists (deq97: 0; census: 11 of 200; p*_nf: 50 of 55; `C43PInst.lean`).
import hashlib
import itertools
import os
import re
import subprocess
import sys

import pytest

import stage498_c43p_gen as G

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')


def _s497():
    """the untracked Stage 497 directory: here, or in the main checkout when run from a worktree"""
    cands = [os.path.join(HERE, 'prototypes', 'stage497')]
    try:
        common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'], cwd=HERE,
                                capture_output=True, text=True, check=True).stdout.strip()
        cands.append(os.path.join(os.path.dirname(common), 'probes', 'prototypes', 'stage497'))
    except (OSError, subprocess.CalledProcessError):
        pass
    for c in cands:
        if os.path.exists(os.path.join(c, 'E_proofs.json')):
            return c
    return cands[0]


S497 = _s497()
# provenance digests of the untracked Stage 497 files this stage re-derives
EPROOFS_SHA = '9fd06641ac4f596bf8a989ae9a063d114ac790b31b53b01e387588b82d531030'
SYMEXP_SHA = '6f63030ba7dffc34d5c9a0886cf758d0ab9c87e4191006edd12127e1ded1fdc4'


def sha_file(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


@pytest.fixture(scope='module')
def res():
    return G.build()


@pytest.fixture(scope='module')
def disk():
    """the obligation list re-parsed from the block on disk: [(q, s, r, w, toks)]"""
    blk = G.block_on_disk()
    out = []
    for j, body in re.findall(r'def eobl_(\d+) : List \(Nat × Nat × Nat × List Nat × List Nat\) := \[(.*?)\]\n\n',
                              blk, re.S):
        for q, s, r, w, t in re.findall(r'\((\d+), (\d+), (\d+), \[([\d, ]*)\], \[([\d, ]*)\]\)', body):
            out.append((int(q), int(s), int(r), tuple(int(x) for x in w.replace(',', ' ').split()),
                        [int(x) for x in t.replace(',', ' ').split()]))
    return out


def test_block_on_disk_matches(res):
    assert G.block_on_disk() == G.emit(res)


def test_hashseed_independent():
    outs = []
    for seed in ('0', '1', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', 'stage498_c43p_gen.py', '--emit'], cwd=HERE, env=env,
                                   capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] == outs[2]


def test_pairs_and_live():
    src = open(os.path.join(LEAN_DIR, 'C45Check.lean')).read()
    body = re.search(r'def PAIRS : List \(Nat × Nat\) := \[(.*?)\]', src, re.S).group(1)
    lean = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
    assert lean == G.PAIRS
    assert len(G.LIVE) == 29 and 4 not in G.LIVE and 11 not in G.LIVE and 1 in G.LIVE
    assert sum(G.live(q) for q, _ in G.PAIRS) == 30


def test_counts(res):
    assert len(res) == 378
    assert sum(len(t) for *_, t in res) == 1401
    assert all(len(w) <= 1 for _, _, _, w, _ in res)
    assert G.t2_facts()


@pytest.mark.skipif(not os.path.exists(os.path.join(S497, 'E_proofs.json')), reason='untracked Stage 497 files absent')
def test_proofs_equal_stage497(res):
    import json
    assert sha_file(os.path.join(S497, 'E_proofs.json')) == EPROOFS_SHA
    assert sha_file(os.path.join(S497, 'symexp.py')) == SYMEXP_SHA

    def fl(p, o):
        k = p[0]
        if k == 'lemE':
            o.append(G.LEME)
        elif k == 'hnf':
            o.append(G.HNFU if p[1] == 'u' else G.HNFC)
            fl(p[2], o)
        elif k == 'step':
            o.append(G.STEP)
            fl(p[1], o)
        elif k == 'unfold':
            o.append(G.UNFOLD)
            for c in p[2]:
                fl(c, o)
        elif k == 'split':
            o.append(G.split_tok(p[1]))
            fl(p[2], o)
        else:
            raise ValueError(k)
        return o
    theirs = [((o[1], o[2], o[3], tuple(o[4])), fl(pf, [])) for o, pf in json.load(open(os.path.join(S497,
                                                                                                    'E_proofs.json')))]
    ours = [((q, s, r, tuple(w)), t) for q, s, r, w, t in res]
    assert theirs == ours


def test_disk_proofs_check(disk):
    assert [(q, s, r, w) for q, s, r, w, _ in disk] == G.obligations()
    for q, s, r, w, toks in disk:
        assert G.check(toks, [G.root(q, s, r, w)])


def test_mutation_drop_token(disk):
    """a dropped token is rejected, except a `split i` directly followed by `hnfU` (then `hnfU` on the two-copy goal
    `S A B` is an equally valid proof: the hnf rule does not need a single copy; 125 cases)"""
    alt = 0
    for q, s, r, w, toks in disk:
        for i in range(len(toks)):
            if G.check(toks[:i] + toks[i + 1:], [G.root(q, s, r, w)]):
                assert toks[i] >= 5 and toks[i + 1] == G.HNFU, (q, s, r, w, i)
                alt += 1
    assert alt == 125


def test_mutation_dead_T(disk):
    """with T declared dead (state 11) the induction hypothesis never applies: 378/378 rejected"""
    for q, s, r, w, toks in disk:
        assert not G.check(toks, [G.root(G.DEAD, s, r, w)])


def test_mutation_hnf_swap(disk):
    rej = tot = 0
    for q, s, r, w, toks in disk:
        for i, t in enumerate(toks):
            if t in (G.HNFU, G.HNFC):
                m = list(toks)
                m[i] = G.HNFC if t == G.HNFU else G.HNFU
                tot += 1
                rej += not G.check(m, [G.root(q, s, r, w)])
    assert tot > 0 and rej == tot


def test_mutation_split_out_of_range(disk):
    for q, s, r, w, toks in disk:
        for i, t in enumerate(toks):
            if t >= 5:
                m = list(toks)
                m[i] = 5 + 99
                assert not G.check(m, [G.root(q, s, r, w)])


def test_strata_counts():
    c = G.strata_counts(13)
    assert sum(c[n][0] for n in range(1, 13)) == 265096
    assert sum(c[n][1] for n in range(1, 13)) == 108575
    assert c[13][:2] == (738191, 262995)
    assert all(c[n][2] == 0 for n in c)


def contexts(n):
    """all one-hole contexts with n leaves"""
    if n == 1:
        yield 'Y'
        return
    for k in range(1, n):
        for f in itertools.chain(pures(k)):
            for x in contexts(n - k):
                yield ('@', f, x)
        for f in contexts(k):
            for x in pures(n - k):
                yield ('@', f, x)


def pures(n):
    if n == 1:
        yield 'S'
        return
    for k in range(1, n):
        for f in pures(k):
            for x in pures(n - k):
                yield ('@', f, x)


def test_in_p_matches_dp():
    c = G.strata_counts(7)
    for n in range(1, 8):
        rej = inp = 0
        for t in contexts(n):
            q = G.ctx_state(t)[0]
            if q != G.ACC:
                rej += 1
                inp += G.in_p(t)
            else:
                assert not G.in_p(t)
        assert (rej, inp) == c[n][:2]


def parse_lean_ctx(s):
    toks = re.findall(r'\(|\)|\.app|\.S|\.hole', s)
    pos = 0

    def go():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == '.S':
            return 'S'
        if t == '.hole':
            return 'Y'
        assert t == '(' and toks[pos] == '.app'
        pos += 1
        f, x = go(), go()
        assert toks[pos] == ')'
        pos += 1
        return ('@', f, x)
    r = go()
    assert pos == len(toks)
    return r


def lean_rows(fname, name, nfields):
    src = open(os.path.join(LEAN_DIR, fname)).read()
    body = src.split('def %s : List ' % name)[1].split(':= [', 1)[1].split(']\n')[0]
    out = []
    for line in filter(str.strip, body.split('\n')):
        line = line.strip().rstrip(',')
        if nfields == 0:
            out.append(parse_lean_ctx(line))
        else:
            m = re.match(r'\(' + r'\d+, ' * nfields + r'(.*)\)$', line)
            out.append(parse_lean_ctx(m.group(1)))
    return out


def test_in_p_kernel_counts():
    deq = lean_rows('CertAut.lean', 'deq_f47', 0) + lean_rows('CertAut.lean', 'deq_fr50', 0)
    assert len(deq) == 97 and not any(G.in_p(t) for t in deq)
    census = lean_rows('SpineBottomData.lean', 'census', 2)
    assert len(census) == 200 and sum(G.in_p(t) for t in census) == 11
    nf = sum((lean_rows('Certify.lean', 'p%d_nf' % k, 1) for k in (1, 2, 3, 4)), [])
    assert len(nf) == 55 and sum(G.in_p(t) for t in nf) == 50
