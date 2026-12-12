# Stage 494 tests: the generator of the c45data block of Universality/C45Data.lean (probes/stage494_c45_gen.py).
#
# * regeneration is byte-identical with the block on disk and independent of PYTHONHASHSEED;
# * the H table is CertAut.lean's (re-parsed), the 34 reachable pairs equal C45Check.lean's `PAIRS`;
# * the obligation list: 929 = 297 + 310 + 17 + 17 + 217 + 71 (states 0, 2, 7, 8, 5, 9; none for 6 and 10), equal to
#   Stage 493's list (`symcert.obligations`, untracked; provenance digests below) when that file is present;
# * every proof token list RE-PARSED from the block on disk is accepted by the Python twin of the Lean checker, and the
#   roots are exactly the obligations;
# * mutations are rejected: a dropped token, word -> pure, no induction hypothesis (SELF = 99) in strata B and C,
#   no desc kinds (ckind = 0) in strata B and C; each lemma state removed from L in turn: exactly the needed ones
#   (B: 0, 2; C: 0; D: 7, 8) reject some proof;
# * negative control (R48 §3.5): for every (r, q, s) and every word that H sends to the dead state 11 (and the empty
#   word at a non-accepting d(r, q)) the search finds NO proof — 1,929 combinations, as Stage 493;
# * the M bridge: msig / rmask re-parsed from disk are closed under M's table, accepting M states record only state 4,
#   and on random marked terms with up to 6 holes every hole occurrence's H(t^o) is recorded in rmask[M(t)].
import hashlib
import os
import random
import re
import subprocess
import sys

import pytest

import stage494_c45_gen as G
import stage492_certaut_gen as G92

HERE = os.path.dirname(os.path.abspath(__file__))


def _s493():
    """the untracked Stage 493 directory: here, or in the main checkout when run from a worktree"""
    cands = [os.path.join(HERE, 'prototypes', 'stage493')]
    try:
        common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'], cwd=HERE,
                                capture_output=True, text=True, check=True).stdout.strip()
        cands.append(os.path.join(os.path.dirname(common), 'probes', 'prototypes', 'stage493'))
    except (OSError, subprocess.CalledProcessError):
        pass
    for c in cands:
        if os.path.exists(os.path.join(c, 'symcert.py')):
            return c
    return cands[0]


S493 = _s493()
# provenance digests of the untracked Stage 493 files this stage re-derives
SYMCERT_SHA = '1be2fe2b5a67bb59212a5a051c3efce7c54f5544fb4a87f5b419efc8978db980'
CHECKPF_SHA = '430b3ca83d1708d5e183f1257c0ae7337996d32b0439135e9c42a8f08be4c18e'
RES3_SHA = 'cdb7746d6ba736d0ab3c3284ba286c1f7e9501f4fabba20670938fee50405346'
LEAN_DIR = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')


def sha_file(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


@pytest.fixture(scope='module')
def res():
    return G.build()


@pytest.fixture(scope='module')
def disk():
    """the obligation lists re-parsed from the block on disk: {r: [(q, s, w, toks)]}"""
    blk = G.block_on_disk()
    out = {}
    for r, j, body in re.findall(r'def obl(\d+)_(\d+) : List \(Nat × Nat × List Nat × List Nat\) := \[(.*?)\]\n\n',
                                 blk, re.S):
        rows = re.findall(r'\((\d+), (\d+), \[([\d, ]*)\], \[([\d, ]*)\]\)', body)
        lst = out.setdefault(int(r), [])
        for q, s, w, t in rows:
            lst.append((int(q), int(s), tuple(int(x) for x in w.replace(',', ' ').split()),
                        [int(x) for x in t.replace(',', ' ').split()]))
    return out


def test_block_on_disk_matches(res):
    assert G.block_on_disk() == G.emit(res, G.m_bridge())


def test_hashseed_independent():
    outs = []
    for seed in ('0', '1', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', 'stage494_c45_gen.py', '--emit'], cwd=HERE, env=env,
                                   capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] == outs[2]


def test_table_is_certaut():
    src = open(os.path.join(LEAN_DIR, 'CertAut.lean')).read()
    rows = [int(x) for x in re.search(r'def hrows : List Nat := \[(.*?)\]', src, re.S).group(1)
            .replace(',', ' ').split()]
    for a in range(G.NH):
        for b in range(G.NH):
            assert (rows[a] >> (6 * b)) % 64 == G.hd(a, b)


def test_pairs_match_lean():
    src = open(os.path.join(LEAN_DIR, 'C45Check.lean')).read()
    body = re.search(r'def PAIRS : List \(Nat × Nat\) := \[(.*?)\]', src, re.S).group(1)
    lean = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
    assert lean == G.PAIRS and len(lean) == 34
    assert all(s in (8, 10) for _, s in G.PAIRS)   # R48 review M3: placeholders are never literals


def test_obligation_counts(res):
    counts = {r: len(obs) for _, _, _, per in res for r, obs in per}
    assert counts == {0: 297, 2: 310, 7: 17, 8: 17, 5: 217, 9: 71}
    assert sum(counts.values()) == 929
    assert G.obligations(6) == [] and G.obligations(10) == []
    assert all(len(w) in (1, 2) for r in counts for _, _, w in G.obligations(r))


@pytest.mark.skipif(not os.path.exists(os.path.join(S493, 'symcert.py')), reason='untracked Stage 493 files absent')
def test_obligations_equal_stage493():
    assert sha_file(os.path.join(S493, 'symcert.py')) == SYMCERT_SHA
    assert sha_file(os.path.join(S493, 'checkpf.py')) == CHECKPF_SHA
    assert sha_file(os.path.join(S493, 'out', 'res3.txt')) == RES3_SHA
    theirs = set()
    for line in open(os.path.join(S493, 'out', 'res3.txt')):
        f = line.split()
        if f[0] == 'pos':
            assert f[1] == 'OK'
            theirs.add((int(f[2]), int(f[3]), int(f[4]), tuple(int(x) for x in f[6].split(',')) if f[6] else ()))
    ours = {(r, q, s, tuple(w)) for _, rs, _, _ in G.STRATA for r in rs for q, s, w in G.obligations(r)}
    assert len(theirs) == 929 and ours == theirs


def test_disk_proofs_check(disk):
    n = 0
    for name, rs, L, SELF in G.STRATA:
        for r in rs:
            assert [(q, s, w) for q, s, w, _ in disk[r]] == [(q, s, w) for q, s, w in G.obligations(r)]
            for q, s, w, toks in disk[r]:
                assert G.check(L, SELF, toks, [G.root(r, q, s, w)])
                n += 1
    assert n == 929


def strata_obs(disk):
    for name, rs, L, SELF in G.STRATA:
        for r in rs:
            for q, s, w, toks in disk[r]:
                yield name, r, L, SELF, q, s, w, toks


def test_mutation_drop_token(disk):
    """a dropped token is rejected, except a `ctx i` directly followed by `lem 0` (then `lem i` on the whole goal is
    an equally valid proof: 17 cases in stratum B)"""
    alt = 0
    for name, r, L, SELF, q, s, w, toks in strata_obs(disk):
        for i in range(len(toks)):
            if G.check(L, SELF, toks[:i] + toks[i + 1:], [G.root(r, q, s, w)]):
                assert toks[i] >= 5 and toks[i] % 2 == 1 and toks[i + 1] == G.lem_tok((toks[i] - 5) // 2), (r, q, s, w)
                alt += 1
    assert alt == 17


def test_mutation_word_to_pure(disk):
    for name, r, L, SELF, q, s, w, toks in strata_obs(disk):
        if G.WORD in toks:
            m = [G.PURE if t == G.WORD else t for t in toks]
            assert not G.check(L, SELF, m, [G.root(r, q, s, w)])


def test_mutation_no_ih(disk):
    """strata B and C need the induction hypothesis: every proof uses it"""
    for name, r, L, SELF, q, s, w, toks in strata_obs(disk):
        if name in ('B', 'C'):
            assert not G.check(L, G.NONE_SELF, toks, [G.root(r, q, s, w)])


def test_mutation_no_desc(disk, monkeypatch):
    monkeypatch.setattr(G, 'ckind', lambda r, k, r2: 0)
    for name, r, L, SELF, q, s, w, toks in strata_obs(disk):
        if name in ('B', 'C'):
            assert not G.check(L, SELF, toks, [G.root(r, q, s, w)])


def test_lemma_dependencies(disk):
    """the earlier-stratum lemmas the proofs actually use: B needs 0 and 2, C needs 0, D needs 7 and 8 (none needs
    the trivial 6 and 10); removing a needed state rejects some proof, removing any other rejects none"""
    needed = {'A': set(), 'B': {0, 2}, 'C': {0}, 'D': {7, 8}}
    for name, rs, L, SELF in G.STRATA:
        for x in L:
            rej = sum(not G.check(tuple(y for y in L if y != x), SELF, toks, [G.root(r, q, s, w)])
                      for nm, r, _, _, q, s, w, toks in strata_obs(disk) if nm == name)
            assert (rej > 0) == (x in needed[name]), (name, x, rej)


def negatives():
    out = []
    for name, rs, L, SELF in G.STRATA:
        for r in rs:
            for (q, s) in G.PAIRS:
                q2 = G.hd(r, q)
                if q2 in (G.ACC, G.DEAD):
                    continue
                for r1 in G.S0:
                    q3 = G.hd(q2, r1)
                    if q3 == G.DEAD:
                        out.append((L, SELF, r, q, s, (r1,)))
                        continue
                    if q3 == G.ACC:
                        continue
                    for r2 in G.S0:
                        if G.hd(q3, r2) == G.DEAD:
                            out.append((L, SELF, r, q, s, (r1, r2)))
                out.append((L, SELF, r, q, s, ()))
    return out


def test_negative_control():
    neg = negatives()
    assert len(neg) == 1929
    for L, SELF, r, q, s, w in neg:
        srch = G.Search(L, SELF, budget=20000)
        try:
            p = srch.prove(G.root(r, q, s, w))
        except G.Fail:
            p = None
        assert p is None, (r, q, s, w)


# --- the M bridge -----------------------------------------------------------------------------------------------------
def parse_list(name):
    blk = G.block_on_disk()
    return [int(x) for x in re.search(r'def %s : List Nat := \[(.*?)\]' % name, blk, re.S).group(1)
            .replace(',', ' ').split()]


def test_bridge_closed():
    msig, rmask = parse_list('msig'), parse_list('rmask')
    b = G92.build()
    rbit = lambda m, q: (rmask[m] >> q) & 1
    assert msig[0] == 0 and msig[1] == 10 and rbit(1, 1)
    for a in range(40):
        for c in range(40):
            assert msig[b.T[a][c]] == G.hd(msig[a], msig[c])
            for q in range(64):
                if rbit(a, q):
                    assert rbit(b.T[a][c], G.hd(q, msig[c])) and rbit(b.T[c][a], G.hd(msig[c], q))
        if b.acc[a]:
            assert all(q == 4 for q in range(64) if rbit(a, q))


def test_bridge_random_terms():
    msig, rmask = parse_list('msig'), parse_list('rmask')
    b = G92.build()
    rng = random.Random(494)

    def rand(n, holes):
        if n == 1:
            return 'Y' if rng.random() < holes else 'S'
        k = rng.randint(1, n - 1)
        return (rand(k, holes), rand(n - k, holes))

    def mval(t):
        if t == 'S':
            return 0
        if t == 'Y':
            return 1
        return b.T[mval(t[0])][mval(t[1])]

    def hq(t):
        """[H(t^o)] over hole occurrences, others in state 10; and the omega-state"""
        if t == 'S':
            return [], 0
        if t == 'Y':
            return [1], 10
        (qf, sf), (qx, sx) = hq(t[0]), hq(t[1])
        return [G.hd(q, sx) for q in qf] + [G.hd(sf, q) for q in qx], G.hd(sf, sx)

    for _ in range(3000):
        t = rand(rng.randint(1, 16), 0.25)
        qs, s = hq(t)
        if len(qs) > 6:
            continue
        m = mval(t)
        assert msig[m] == s
        assert all((rmask[m] >> q) & 1 for q in qs)
        assert b.acc[m] == all(q == 4 for q in qs)
