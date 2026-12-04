# probes/test_stage439_closed.py -- Stage 439: the closed W-base route (wbaseLeft vs wbaseRight1 = S S c y v1, no
# W-atoms) in the twin's template chain after direct, its emitter branch, and the 224 re-run output path
import os, sys, json
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage435_wbase as W
import stage436_shiftat as S6
import stage437_templates as T

HERE = os.path.dirname(os.path.abspath(__file__))
Y202 = 'S S (S S (S S (S (S (S S)) (S S))))'     # q = 2, closes with Stage 434 rules only (no witness)
Y204 = 'S S (S S (S (S S S) S (S S S)))'         # q = 2, one template witness
Y35  = 'S S (S S (S S)) (S S) (S (S S) S)'       # q = 5

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0; H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches(); yield; T.reset_caches()

def test_wbase_right1_lean():
    ysym = C.sym_parse(Y204)
    assert C.lean_sterm(W.wbase_right1(ysym)) == \
        f"(.app (.app (.app (.app .S .S) (.app (.app .S (.app .S .S)) (.app .S .S))) {C.lean_sterm(ysym)}) (.var 1))"

def test_closed_route_three_y():
    for y, nwit in ((Y202, 0), (Y204, 1), (Y35, 3)):
        T.reset_caches()
        assert not S6.certify2(y)['ok']
        r = T.certify3(y)
        assert r['ok'] and r['route'] == 'templates' and r['via'] == 'closed', y
        assert len(r['witnesses']) == nwit and T.check_route(y, r), y

def test_three_template_y_routes_unchanged():
    for y in T.Y_TEMPLATES:
        T.reset_caches()
        assert T.certify3(y)['via'] == 'direct'

def test_emit_closed(tmp_path):
    p = tmp_path / 'x.lean'
    T.emit_examples(str(p), [Y202], prefix='yC')
    s = p.read_text()
    assert 'def yC00cert : Cert :=' in s
    assert ('theorem yC00S : Layer2Slots yC00 (lOf yC00l) 2 := Layer2Slots.ofWCertClosed yC00R yC00sym (by decide) '
            'rfl (by decide) yC00cert (by decide)') in s

def test_cert_depth_and_tags():
    for y, depth, tags in ((Y202, 7, ['hnfVsDiv', 'peel']), (Y204, 4, ['ehnfVsDiv', 'epeel', 'peel'])):
        T.reset_caches()
        c = T.certify3(y)['cert']
        assert (T.cert_depth(c), T.cert_tags(c)) == (depth, tags), y

def test_rerun224_output_path(tmp_path):
    out = tmp_path / 'r.jsonl'; lst = tmp_path / 'l.txt'
    lines = open(os.path.join(HERE, 'stage439_list224.txt')).readlines()
    assert len(lines) == 224
    lst.write_text(lines[0])
    before = [open(p, 'rb').read() for p in (T.RERUN, os.path.join(HERE, 'stage438_rerun235.jsonl'))]
    T.rerun567(0, str(lst), str(out))
    after = [open(p, 'rb').read() for p in (T.RERUN, os.path.join(HERE, 'stage438_rerun235.jsonl'))]
    assert out.exists() and after == before
    assert json.loads(out.read_text())['i437'] == 0   # the 224 list's first y is Stage 437's i 0

def _swap_leaf(c, old, new):
    if c[0] == old:
        return (new,)
    if c[0] == 'peel':
        return c[:2] + (_swap_leaf(c[2], old, new),) + c[3:]
    raise AssertionError(c[0])

def test_closed_route_rejects_mutant_and_old_pair():
    ysym = C.sym_parse(Y202)
    r = T.certify3(Y202)
    mutant = _swap_leaf(r['cert'], 'hnfVsDiv', 'arity')
    assert mutant != r['cert'] and not T.check_route(Y202, dict(r, cert=mutant))
    _, lsym = C.sym_round(Y202)
    assert not T.check_cert([], len(lsym), ysym, lsym, T.CERT_FUEL, W.wbase_left(ysym), 'v3', r['cert'])
