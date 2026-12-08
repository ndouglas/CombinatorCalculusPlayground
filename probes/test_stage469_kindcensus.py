# Stage 469 tests: the exact kind census (probes/stage469_kindcensus.py) and its Lean schema
# (Universality/HnfSep.lean).
#
# * the store's state is HnfAut.st (tree recursion of stage468_hnfaut) and its head step is S a b c -> a c (b c);
# * certified(): the outside items of the shortest state-34 prefix, on synthetic spines;
# * the scalar schema checker on synthetic pairs (st / arity / nf / depth 2 A and B), and None on equal items;
# * the vectorised pair test agrees with the scalar one on every pair of a sample;
# * 0 separations of a term against its own random reducts (steps at random redexes, not only head steps), at
#   depth <= 2 and by the deep nests;
# * agreement with R31 on its seeded verdict sample: no exact separation of an R31-joined pair; every sampled R31
#   kappa separation reproduced; the join witnesses re-check;
# * an independent re-check of sampled separations with tree terms (no store, no hash-consing);
# * the kernel instance in HnfSep.lean is exactly what lean_instance() emits.
import os
import random

import numpy as np
import pytest

import stage468_hnfaut as HA
import stage469_kindcensus as K

HERE = os.path.dirname(os.path.abspath(__file__))
HNFSEP = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality', 'HnfSep.lean')
FAST = dict(H=1500, NI=120, HC=300, NFS=200, NFZ=200, NI2=16, M2=12, H2=600)


@pytest.fixture(scope='module')
def reuse():
    return K.load_reuse()


@pytest.fixture(scope='module')
def terms(reuse):
    return reuse['terms']


# ---- trees (independent of the store) --------------------------------------------------------------------------

def tstate(t, memo):
    k = id(t)                                   # the memo keeps t alive, so its id is not reused
    if k not in memo:
        memo[k] = (t, 0 if t == 'S' else HA.d(tstate(t[0], memo), tstate(t[1], memo)))
    return memo[k][1]


def tspine(t):
    args = []
    while t != 'S':
        args.append(t[1]); t = t[0]
    return args            # outermost first


def thead(t):
    """one head step on a tree, or None"""
    args = tspine(t)[::-1]  # application order
    if len(args) < 3: return None
    a, b, c = args[:3]
    r = ((a, c), (b, c))
    for x in args[3:]: r = (r, x)
    return r


def redexes(t, path=''):
    out = []
    if t != 'S':
        if t[0] != 'S' and t[0][0] != 'S' and t[0][0][0] == 'S':
            out.append(path)
        out += redexes(t[0], path + 'L') + redexes(t[1], path + 'R')
    return out


def contract(t, path):
    if not path:
        x, y, z = t[0][0][1], t[0][1], t[1]
        return ((x, z), (y, z))
    if path[0] == 'L': return (contract(t[0], path[1:]), t[1])
    return (t[0], contract(t[1], path[1:]))


def leaves(t):
    return 1 if t == 'S' else leaves(t[0]) + leaves(t[1])


def random_reduct(t, rng, steps, max_leaves=300):
    for _ in range(steps):
        rs = redexes(t)
        if not rs: break
        u = contract(t, rng.choice(rs))
        if leaves(u) > max_leaves: break
        t = u
    return t


# ---- basic pieces ----------------------------------------------------------------------------------------------

def test_store_state_is_hnfaut_state(terms):
    st = K.Store(); memo = {}
    for s in terms[::97]:
        x = st.parse(s)
        assert st.st[x] == HA.state(HA.parse(s)) == K.INF
        stack = st.spine(x)
        tr = HA.parse(s)
        for _ in range(30):
            assert K.head_step(st, stack)
            tr = thead(tr)
            y = st.apps(0, stack[::-1])
            assert st.show(y) == HA.show(tr)
            assert st.st[y] == tstate(tr, memo) == K.INF


def test_certified_synthetic(terms):
    st = K.Store()
    H = st.parse(terms[0])                       # in state 34
    xs = [st.parse('S'), st.parse('S S'), st.parse('S S S')]
    t = st.apps(H, xs)
    stack = st.spine(t)
    assert K.certified(st, stack) >= 3           # the three items lie outside a state-34 prefix
    assert [st.st[stack[P]] for P in range(3)] == [st.st[x] for x in xs[::-1]]
    # S S S S is not in state 34: no certified position
    assert K.certified(st, st.spine(st.parse('S S S S'))) == 0


def mk(H_txt, items):
    return H_txt if not items else '(' + H_txt + ') ' + ' '.join('(' + x + ')' for x in items)


def first_small(pred, n=7):
    import stage444_deep as Dp
    for m in range(1, n + 1):
        for s in Dp.all_terms(m):
            r = pred(s)
            if r: return r
    return None


def test_separate_synthetic(terms):
    H = terms[0]
    lim = dict(FAST, NI=5, NI2=5)
    p = lambda items: K.profile(mk(H, items), lim)
    assert K.separate(p(['S']), p(['S'])) is None
    assert K.separate(p(['S']), p(['S S'])) == ('st', 0)
    assert K.separate(p(['S', 'S']), p(['S S', 'S']))[0] == 'st'
    # depth 1 'nf': two hnf items of one state and arity with distinct normal forms
    def nf_pair():
        import stage444_deep as Dp
        st = K.Store(); seen = {}
        for m in range(1, 8):
            for s in Dp.all_terms(m):
                x = st.parse(s)
                h = K.hnf(st, x, 50)
                n = K.nf(st, x, 100, 100) if h else None
                if n is None: continue
                key = (st.st[x], h[0])
                if key in seen and seen[key][1] != n: return seen[key][0], s
                seen.setdefault(key, (s, n))
        return None
    a, b = nf_pair()
    r = K.separate(p([a]), p([b]))
    assert r is not None and r[0] in ('nf', 'B') and r[1] == 0
    # depth 2 'A': two state-34 items whose own outermost items differ in state
    r = K.separate(p([mk(H, ['S'])]), p([mk(H, ['S S'])]))
    assert r == ('A', 0, 0)
    # depth 2 'B': two arity-1 hnfs S x, S y of one state with x, y of different states (x head-divergent, so S x
    # has no normal form and the 'nf' reason cannot fire first)
    def b_pair(s):
        st = K.Store(); y = st.parse(s)
        if st.st[y] != K.INF and HA.d(0, st.st[y]) == HA.d(0, K.INF): return H, s
        return None
    a, b = first_small(b_pair)
    r = K.separate(p(['S (' + a + ')']), p(['S (' + b + ')']))
    assert r == ('B', 0, 0)


def test_vectorised_matches_scalar(terms):
    rng = random.Random(1)
    sample = rng.sample(terms, 60) + [terms[1374], terms[1748], terms[1673], terms[1674]]
    profs = [K.profile(s, FAST) for s in sample]
    X = K.features(profs, FAST['NI'], FAST['NI2'], FAST['M2'])
    codes = K.pair_reasons(X)
    I, J = np.triu_indices(len(profs), 1)
    for k in range(len(I)):
        r = K.separate(profs[I[k]], profs[J[k]])
        c = codes[k]
        assert (r is None) == (c < 0), (sample[I[k]], sample[J[k]], r, c)
        if r is not None: assert K.REASONS[c] == r[0]


def test_random_reducts_never_separated(terms):
    rng = random.Random(469)
    for s in rng.sample(terms, 25):
        t = HA.parse(s)
        p = K.profile(s, FAST)
        for steps in (3, 9, 25):
            u = random_reduct(t, rng, steps)
            us = HA.show(u)
            assert K.separate(p, K.profile(us, FAST)) is None, (s, us)
            assert K.deep_separate(s, us, max_depth=2, np_=20, hs=800, hc=200) is None, (s, us)


def test_deep_separate(terms):
    assert K.deep_separate(terms[1374], terms[1748]) == ('A', 0, 'B', 0, 'A', 1, 'st')
    assert K.deep_separate(terms[1673], terms[1674]) is not None
    assert K.deep_separate(terms[1673], terms[1673]) is None


# ---- R31 agreement --------------------------------------------------------------------------------------------

def test_reuse_shape(reuse):
    assert reuse['format'] == 'stage469-reuse/1'
    assert len(reuse['terms']) == 4092 and len(set(reuse['terms'])) == 4092
    assert sorted(reuse['terms']) == sorted(HA.universe(11))
    assert len(reuse['joins']) == 2654


def test_join_witnesses_recheck(reuse):
    lab = K.join_classes(4092, reuse['joins'], reuse['terms'], check=True)
    assert len(set(lab.tolist())) == 4092 - 2654


def test_r31_sample_agreement(reuse, terms):
    smp = reuse['r31_sample']
    cache = {}

    def prof(i):
        if i not in cache: cache[i] = K.profile(terms[i])
        return cache[i]
    rng = random.Random(7)
    for i, j in rng.sample(smp['joined'], 60):
        assert K.separate(prof(i), prof(j)) is None, (i, j)
    hit = sum(K.separate(prof(i), prof(j)) is not None for i, j in rng.sample(smp['kappa'], 60))
    assert hit == 60
    hit = sum(K.separate(prof(i), prof(j)) is not None for i, j in rng.sample(smp['undecided'], 60))
    assert hit == 60


def test_independent_tree_recheck(reuse, terms):
    """for sampled separated pairs, re-derive the schema's hypotheses with tree terms and HA.state only"""
    rng = random.Random(11)
    pairs = rng.sample(reuse['r31_sample']['undecided'], 15) + rng.sample(reuse['r31_sample']['kappa'], 15)
    for i, j in pairs:
        r = K.separate(K.profile(terms[i]), K.profile(terms[j]))
        assert r is not None and r[0] == 'st'
        P = r[1]
        items = []
        for s in (terms[i], terms[j]):
            st = K.Store()
            n, _ = K.first_cert(st, st.parse(s), P)
            t = HA.parse(s); memo = {}
            for _ in range(n): t = thead(t)
            args = tspine(t)                       # outermost first
            # prefix = S applied to args[P+1:] in application order must be in state 34
            q = 0
            for x in args[P + 1:][::-1]: q = HA.d(q, tstate(x, memo))
            assert q == K.INF
            items.append(tstate(args[P], memo))
        assert items[0] != items[1]


def test_lean_instance_in_file():
    txt = K.lean_instance('inst_115_2628', 'S (S S) S (S S S) S S', 'S (S S) (S (S S) S) (S S S) S', 0,
                           'R31 left this pair undecided')
    assert txt in open(HNFSEP).read()


@pytest.mark.skipif(__import__('shutil').which('lake') is None, reason='needs lake')
def test_kernel_spot_check(reuse, terms, tmp_path):
    """8 sampled census separations (R31 kappa / undecided) emitted as HnfSep instances and checked by the kernel"""
    import subprocess
    rng = random.Random(3)
    pairs = rng.sample(reuse['r31_sample']['undecided'], 4) + rng.sample(reuse['r31_sample']['kappa'], 4)
    src = ['import CombinatorCalculusPlayground.Universality.HnfSep', 'open Term HnfSep', 'namespace Spot']
    for i, j in pairs:
        r = K.separate(K.profile(terms[i]), K.profile(terms[j]))
        assert r is not None and r[0] == 'st'
        src.append(K.lean_instance('c_%d_%d' % (i, j), terms[i], terms[j], r[1]))
    src += ['end Spot', '#print axioms Spot.c_%d_%d' % tuple(pairs[0])]
    f = tmp_path / 'Spot.lean'
    f.write_text('\n\n'.join(src) + '\n')
    p = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=os.path.join(HERE, '..'), capture_output=True, text=True,
                       timeout=300)
    assert p.returncode == 0, p.stdout + p.stderr
    assert "depends on axioms: [propext, Quot.sound]" in p.stdout
