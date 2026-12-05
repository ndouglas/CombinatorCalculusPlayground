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
