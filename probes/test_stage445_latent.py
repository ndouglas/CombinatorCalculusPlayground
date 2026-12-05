# Stage 445 tests: the latent probe (latent prune mirroring Latent.lean, certify, classify).
import stage444_deep as D
import stage445_latent as L


def _latent(s):
    st = D.Store(); return L.latent(st, st.parse(s))


def test_latent_matches_lean():
    # the eight `decide` examples of Universality/Latent.lean (hole = Y)
    assert _latent('S Y S S') is True
    assert _latent('S S Y S') is True
    assert _latent('S S S Y') is False
    assert _latent('S Y S') is False
    assert _latent('Y') is False
    assert _latent('Y S') is True
    assert _latent('S (Y Y)') is False
    assert _latent('S Y S S S') is True


def test_certify_latent():
    # Review Focus 5: S [] S (S S (S [] S S)) -- the copied third argument holds an inner latent redex
    st = D.Store(); u = st.parse('S Y S (S S (S Y S S))')
    assert L.latent(st, u)
    c = L.certify(st, u, 100)
    assert c is not None and not st.UA[c]


def test_certify_gives_up_on_non_latent():
    st = D.Store(); u = st.parse('S S S Y')
    assert L.certify(st, u, 50) is None


def test_1472_latent():
    r = L.classify('S (S S (S S)) S (S S S)', 'LLRRR')
    assert r[0] == 'latent' and r[1] <= 2


def test_6321_hard():
    r = L.classify('S (S S S) (S S) (S (S S)) S', 'LR', levels=8, cert_steps=60, bfs_nodes=10)
    assert r[0] == 'hard'


def test_6321_hard_and_1472_latent_at_small_budget():
    # positive control at the same small budget
    r = L.classify('S (S S (S S)) S (S S S)', 'LLRRR', levels=8, cert_steps=60, bfs_nodes=10)
    assert r[0] == 'latent'


def test_all_und_tids_resolve():
    T = L.load_terms()
    tids = {l.split('\t')[1] for l in open(L.os.path.join(L.HERE, 'prototypes', 'stage445', 'j10_und.tsv'))}
    assert len(tids) == 672 and all(t in T and T[t] for t in tids)


def test_latent_iff_no_live_copies():
    # latent(u) == (live_copies(u) == 0) on every level node of a sample of the census runs
    rows = [l.rstrip('\n').split('\t') for l in open(L.os.path.join(L.HERE, 'prototypes', 'stage445', 'j10_und.tsv'))]
    T = L.load_terms()
    for s, tid, path in rows[::90]:
        st, o = L.trace_nodes(T[tid], path, 12)
        for u in o['U']:
            assert L.latent(st, u) == (L.live_copies(st, u) == 0), (tid, path)
