# probes/test_stage436_shiftat.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage435_wbase as W
import stage436_shiftat as T

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120

# the first y (terms(n) order, n = 5 .. 10) certified by layers only: via the q - d closure alone, and via engShift
Y_SYM = 'S (S S S) (S (S S)) (S (S S))'      # q = 6: layers d = 1, 2 close D to [1, 5, 2, 4] (q - 2 = 4)
Y_ENG1 = 'S S (S S) (S S) (S (S S) S)'       # q = 4: d = 1, then d = 2 using engShift at residues in [1, 3]
Y_ENG2 = 'S S S S (S S) (S (S S) S)'
# the first q = 2 y (terms(n) order, n = 5 .. 10) certified by the wlayers route only: the layer d = 1 gives D = [1],
# then the direct W-base pair is refuted with engShift
Y_Q2 = 'S S (S S S (S (S S)) S)'

def has_engshift(c):
    if c == ('engShift',):
        return True
    if isinstance(c, (tuple, list)):
        return any(has_engshift(x) for x in c if isinstance(x, (tuple, list)))
    return False

def test_closeD():
    assert T.close_d(6, [], 2) == [2, 4]
    assert T.close_d(6, [], 3) == [3]
    assert T.close_d(6, [2, 4], 4) == [2, 4]
    assert T.close_d(6, [], 6) == []
    assert T.close_d(5, [3], 2) == [3, 2]            # the Lean smoke test: appended at the end

def test_forty_census_y_unchanged():
    for y, _ in C.ys_table():
        r1, r2 = W.certify1(y), T.certify2(y)
        assert r2['ok'] and r2['route'] in ('shift', 'direct') and r2['route'] == r1['route']

def test_symmetry_only_y():
    assert T.EXAMPLES == [Y_SYM, Y_ENG1, Y_ENG2, Y_Q2]
    assert not W.certify1(Y_SYM)['ok']
    r = T.certify2(Y_SYM)
    assert r['ok'] and r['route'] == 'layers'
    assert not any(has_engshift(c) for _, _, c in r['layers'])

def test_engshift_y():
    for y in (Y_ENG1, Y_ENG2):
        assert not W.certify1(y)['ok']
        r = T.certify2(y)
        assert r['ok'] and r['route'] == 'layers'
        assert any(has_engshift(c) for _, _, c in r['layers'])

def test_layers_out_of_order_rejected():
    r = T.certify_layers(Y_ENG1)
    ysym = C.sym_parse(Y_ENG1)
    assert T.check_layers(ysym, r['lsym'], r['q'], r['layers'])
    # the engShift layer needs a distance proved by an earlier layer
    assert not T.check_layers(ysym, r['lsym'], r['q'], r['layers'][::-1])

def test_engshift_residue_rejected():
    q, k = 3, 2
    x = C.sym_app('v0', *['S'] * k)
    same = C.sym_app('v1', *['S'] * (k + q))         # residue 0: never in D
    near = C.sym_app('v1', *['S'] * (k + 1))         # residue 1
    assert not T.check_cert([], q, 'S', [], 0, x, same, ('engShift',))
    assert not T.check_cert([1, 2], q, 'S', [], 0, x, same, ('engShift',))
    assert T.check_cert([1], q, 'S', [], 0, x, near, ('engShift',))          # fuel-free leaf rule
    assert not T.check_cert([2], q, 'S', [], 0, x, near, ('engShift',))
    w = C.sym_app('v2', *['S'] * (k + 1))            # a W-atom head
    assert not T.check_cert([1], q, 'S', [], 0, x, w, ('engShift',))

def test_altered_layer_rejected():
    r = T.certify_layers(Y_SYM)
    ysym, lsym, q, layers = C.sym_parse(Y_SYM), r['lsym'], r['q'], r['layers']
    assert T.check_layers(ysym, lsym, q, layers)
    d, s, c = layers[0]
    assert not T.check_layers(ysym, lsym, q, [(d + 1, s, c)] + layers[1:])
    assert not T.check_layers(ysym, lsym, q, [(d, s + 1, c)] + layers[1:])
    assert not T.check_layers(ysym, lsym, q, [(q, s, c)] + layers[1:])
    assert not T.check_layers(ysym, lsym, q, [])

def test_census_classes_small():
    t2, t1 = T.census(7), W.census(7)
    assert sum(t2.values()) == sum(t1.values()) == 1 + 1 + 2 + 5 + 14 + 42 + 132
    for (n, k), v in t1.items():
        if k != 'uncertified':
            assert t2[(n, k)] == v
    layers = sum(v for (n, k), v in t2.items() if k == 'ok:layers')
    unc1 = sum(v for (n, k), v in t1.items() if k == 'uncertified')
    unc2 = sum(v for (n, k), v in t2.items() if k == 'uncertified')
    assert unc1 == unc2 + layers
    assert layers == 0 and unc1 == 0          # every y <= 7 leaves is already decided by Stage 435's classes

def test_wlayers_q2_y():
    assert not W.certify1(Y_Q2)["ok"]
    r = T.certify2(Y_Q2)
    assert r["ok"] and r["route"] == "wlayers" and r["q"] == 2
    assert [(d, s) for d, s, _ in r["layers"]] == [(1, 0)] and r["D"] == [1]
    assert has_engshift(r["cert"])

def test_wlayers_twin_rejects():
    r = T.certify2(Y_Q2)
    ysym, lsym, q, layers, c = C.sym_parse(Y_Q2), r["lsym"], r["q"], r["layers"], r["cert"]
    assert T.check_layers_w(ysym, lsym, q, layers, c)
    # the direct certificate needs D = [1]: rejected under D = [] (no layers, or checkCert directly)
    assert not T.check_layers_w(ysym, lsym, q, [], c)
    assert not T.check_cert([], q, ysym, lsym, T.CERT_FUEL, W.wbase_left(ysym), "v3", c)
    d, s, c1 = layers[0]
    assert not T.check_layers_w(ysym, lsym, q, [(d + 1, s, c1)], c)     # d > q - 1
    assert not T.check_layers_w(ysym, lsym, q, [(0, s, c1)], c)         # d = 0
    assert not T.check_layers_w(ysym, lsym, q, [(d, s + 1, c1)], c)     # s + d = q

def test_wlayers_classify():
    assert T.classify2(Y_Q2) == "ok:wlayers"
    for y in (Y_SYM, Y_ENG1, Y_ENG2):                  # q >= 3 with q - 2 in D: the layers route is unchanged
        assert T.classify2(y) == "ok:layers" and T.certify2(y)["route"] == "layers"
