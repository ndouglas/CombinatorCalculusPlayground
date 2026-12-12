# Stage 496 tests: the generator of the spinedata block of Universality/SpineBottomData.lean
# (probes/stage496_spine_gen.py), and the Python twin of SpineBottom.lean's exposure checker.
#
# * regeneration is byte-identical with the block on disk and independent of PYTHONHASHSEED;
# * the 97 deep-equal rows re-parsed from disk are CertAut's deq contexts (stage492 deq_pairs), all expose by round 6;
# * the census sample: 200 rows, 25 per class x stratum, re-parsed from disk; when the untracked fz3.jsonl is present
#   its digest matches and re-selection reproduces the tracked sample JSON;
# * the C30 pair exposes at round 2 at the address [node 3, s1, node 2] (as `c30_address` in the kernel);
# * negative control: none of the certified (joinable, kernel) census contexts of Certify.lean exposes within 6 rounds;
# * Lemmas B/F/N in Python (property test of the twin's semantics): for random K-free terms t and every one-step
#   reduct t', every address of length <= 3 defined in t is defined in t' with an equal or one-step-reduct subterm;
#   the mutation "no BEKW-34 test in headOk" breaks it.
import hashlib
import os
import random
import re
import subprocess
import sys

import pytest

import stage496_spine_gen as G
import stage492_certaut_gen as G92

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')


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
        if t == '(':
            assert toks[pos] == '.app'
            pos += 1
            f = go()
            x = go()
            assert toks[pos] == ')'
            pos += 1
            return (f, x)
        raise ValueError(t)
    r = go()
    assert pos == len(toks)
    return r


def disk_rows(name):
    blk = G.block_on_disk()
    body = blk.split('def %s : List (Nat × Nat × Ctx) := [' % name)[1].split(']\n')[0]
    out = []
    for line in filter(str.strip, body.split('\n')):
        m = re.match(r'\s*\((\d+), (\d+), (.*)\),?$', line)
        assert m, line
        out.append((int(m.group(1)), int(m.group(2)), parse_lean_ctx(m.group(3))))
    return out


def test_block_on_disk_matches():
    assert G.block_on_disk() == G.emit()


def test_hashseed_independent():
    outs = set()
    for seed in ('0', '1', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        r = subprocess.run([sys.executable, os.path.join(HERE, 'stage496_spine_gen.py'), '--emit'], env=env,
                           capture_output=True, text=True, check=True, cwd=HERE)
        outs.add(hashlib.sha256(r.stdout.encode()).hexdigest())
    assert len(outs) == 1


def test_deq_rows():
    rows = disk_rows('deq97')
    ref = G92.deq_pairs()
    assert len(rows) == 97 == len(ref)
    assert [c for _, _, c in rows] == [c for _, _, c in ref]
    assert [k for k, _, _ in rows] == [int(k[1]) for _, k, _ in ref]
    assert max(r for _, r, _ in rows) == 6


def test_census_sample():
    rows = disk_rows('census')
    assert len(rows) == 200
    from collections import Counter
    assert Counter(k for k, _, _ in rows) == {1: 50, 2: 50, 3: 50, 4: 50}
    assert {r for _, r, _ in rows} == set(range(13))
    for k, r, c in rows:
        assert G.expose_round(G.CLASSES[k - 1], c)[0] == r


def test_fz3_reselection():
    p = G.fz3_path()
    if p is None:
        pytest.skip('untracked fz3.jsonl not present')
    assert hashlib.sha256(open(p, 'rb').read()).hexdigest() == G.FZ3_SHA256
    import json
    assert G.select(p) == json.load(open(G.SAMPLE))


def test_c30():
    c0 = G.parse('S S S (S (S (S Y))) (S (S S))')
    r, a, _ = G.expose_round('P1', c0)
    assert r == 2 and a == [('node', 3), ('s1',), ('node', 2)]


def _certify_cert_ctxs():
    txt = open(os.path.join(LEAN_DIR, 'Certify.lean')).read()
    out = []
    for k, name in ((1, 'p1_cert'), (2, 'p2_cert'), (3, 'p3_cert'), (4, 'p4_cert')):
        body = txt.split('def %s : List (Nat × Ctx) := [' % name)[1].split(')]\n')[0] + ')'
        for line in filter(str.strip, body.split('\n')):
            m = re.match(r'\s*\((\d+), (.*)\),?$', line)
            assert m, line
            out.append((k, parse_lean_ctx(m.group(2))))
    return out


def test_negative_control_certified():
    rows = _certify_cert_ctxs()
    assert len(rows) >= 35
    for k, c in rows:
        assert G.expose_round(G.CLASSES[k - 1], c, max_round=6) is None, G.show(c)


# --- Lemmas B/F/N on the Python twin ------------------------------------------------------------------------------
def steps1(t):
    """all one-step S reducts"""
    out = []
    if isinstance(t, tuple):
        f, x = t
        if isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == 'S':
            a, b = f[0][1], f[1]
            out.append(((a, x), (b, x)))
        out += [(f2, x) for f2 in steps1(f)]
        out += [(f, x2) for x2 in steps1(x)]
    return out


def addresses(t, depth):
    """every token list of length <= depth defined on t, with its subterm"""
    res = [([], t)]
    if depth == 0:
        return res
    toks = [('s1',), ('s2',), ('sc',), ('nf',), ('na',)] + [('node', j) for j in range(G.rh(t) + 1)]
    for k in toks:
        u = G.tok(k, t)
        if u is not None:
            res += [([k] + a, v) for a, v in addresses(u, depth - 1)]
    return res


def extract(a, t):
    for k in a:
        if t is None:
            return None
        t = G.tok(k, t)
    return t


def rand_term(rng, n):
    if n == 1:
        return 'S'
    k = rng.randint(1, n - 1)
    return (rand_term(rng, k), rand_term(rng, n - k))


def reduces_within(x, y, k):
    """x ->* y in at most k steps"""
    front = {x}
    for _ in range(k + 1):
        if y in front:
            return True
        front = {z for w in front for z in steps1(w)}
    return False


def violations(rng, trials, head_ok=None, tok=None, chain=1):
    """addresses of length <= 3 of random t; along a random reduction chain of `chain` steps each address stays
    defined, with a subterm the old one reduces to in at most `chain` steps"""
    old_h, old_t = G.head_ok, G.tok
    if head_ok is not None:
        G.head_ok = head_ok
    if tok is not None:
        G.tok = tok
    bad = 0
    try:
        for _ in range(trials):
            t = rand_term(rng, rng.randint(4, 16))
            ends = [t2 for t2 in steps1(t)]
            if chain > 1:
                ends = []
                for _ in range(3):
                    u = t
                    for _ in range(chain):
                        nxt = steps1(u)
                        if not nxt:
                            break
                        u = rng.choice(nxt)
                    ends.append(u)
            for t2 in ends:
                for a, x in addresses(t, 3):
                    y = extract(a, t2)
                    if y is None or not reduces_within(x, y, chain):
                        bad += 1
    finally:
        G.head_ok, G.tok = old_h, old_t
    return bad


def test_lemma_bfn_property():
    assert violations(random.Random(496), 3000) == 0


def test_lemma_bfn_mutation_breaks():
    # mutation: every application head is inert (drops the BEKW-34 test) -> redex roots count as anchored nodes
    loose = lambda f: f == 'S' or isinstance(f, tuple)
    assert violations(random.Random(496), 3000, head_ok=loose) > 0


def test_lemma_bfn_property_chains():
    assert violations(random.Random(4962), 1500, chain=3) == 0


def test_lemma_bfn_mutation_no_anchored_check():
    # mutation: `node j` returns the spine node at height j whether or not it is anchored
    orig = G.tok

    def tok(k, t):
        if k[0] == 'node':
            return G.node_at(k[1], t)
        return orig(k, t)
    assert violations(random.Random(496), 3000, tok=tok) > 0
