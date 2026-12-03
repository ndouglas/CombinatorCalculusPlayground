import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage435_wbase as W

Q2 = "S S (S S (S (S S) (S S)))"; HOLD = "S (S (S (S S))) S"; COMP = "S S S (S (S S) (S S))"

def test_wbase_left_is_the_saw2W_zero_reduct():
    ysym = C.sym_parse(HOLD)
    a = C.sym_app(ysym, C.sym_app('S', 'S', ysym), 'v0')
    assert W.wbase_left(ysym) == C.sym_app('v0', a, C.sym_app(ysym, 'v0', a))

def test_q2_y_has_a_direct_certificate_of_depth_5():
    r = W.certify1(Q2)
    assert r['q'] == 2 and r['route'] == 'direct' and C.cert_depth(r['cert']) == 5 and r['ok']

def test_hold_out_and_companion_use_the_shift_route():
    h, c = W.certify1(HOLD), W.certify1(COMP)
    assert h['route'] == 'shift' and h['cert'][0] == 0 and h['q'] - 2 == 1
    assert c['route'] == 'shift' and c['cert'][0] == 0 and c['q'] - 2 == 3

def test_all_forty_y_certified():
    rs = [W.certify1(y) for y, _ in C.ys_table()]
    assert len(rs) == 40 and all(r['ok'] for r in rs)
    assert sum(r['route'] == 'direct' for r in rs) == 1

def test_altered_certificates_rejected():
    r = W.certify1(HOLD); ysym = C.sym_parse(HOLD); s, c = r['cert']
    bad = ('peel', 0, c)
    assert not C.check_cert(ysym, r['lsym'], C.CERT_FUEL, C.left_slot(r['lsym'], s), C.right_slot(r['lsym'], s + r['q'] - 2), bad)
    r2 = W.certify1(Q2); ysym2 = C.sym_parse(Q2)
    assert not C.check_cert(ysym2, r2['lsym'], C.CERT_FUEL, W.wbase_left(ysym2), 'v3', ('hnfVsDiv',))
    real = r2['cert']
    def peel_bumped(c):
        # bump the first peel index found, anywhere in the nested certificate
        if isinstance(c, tuple):
            if c and c[0] == 'peel':
                return (c[0], c[1] + 1) + c[2:], True
            out, done = [], False
            for x in c:
                if not done:
                    x, done = peel_bumped(x)
                out.append(x)
            return tuple(out), done
        if isinstance(c, list):
            out, done = [], False
            for x in c:
                if not done:
                    x, done = peel_bumped(x)
                out.append(x)
            return out, done
        return c, False
    def leaf_swapped(c):
        if isinstance(c, tuple):
            return ('arity',) if c == ('hnfVsDiv',) else tuple(leaf_swapped(x) for x in c)
        if isinstance(c, list):
            return [leaf_swapped(x) for x in c]
        return c
    bumped, done = peel_bumped(real)
    swapped = leaf_swapped(real)
    assert done and bumped != real and swapped != real
    for mutant in (bumped, swapped):
        assert not C.check_cert(ysym2, r2['lsym'], C.CERT_FUEL, W.wbase_left(ysym2), 'v3', mutant)

def test_q2_without_direct_certificate_is_uncertified():
    # the first q = 2 y of the 9-leaf row (in terms(9) order) with no direct certificate
    assert W.classify("S S (S S S (S (S S)) S)") == 'uncertified'

def test_census_classes_small():
    t = W.census(7)
    assert sum(t.values()) == 1 + 1 + 2 + 5 + 14 + 42 + 132
    # q<2 is unreachable: C.slots raises first for q <= 1 (q = 0 has no v1; q = 1's only slot is v1, which has no S head)
    assert t[(1, 'round:hnf')] == 1 and t[(4, 'round:Whead')] == 1 and t[(5, 'q<2')] == 0
    assert sum(v for (n, k), v in t.items() if k.startswith('ok')) >= 69   # 69 certified by Stage 434's criterion <= 7

def test_term_table_has_794_rows_all_prefixes_verified():
    kept, dropped = W.kept_and_dropped()
    assert len(kept) == 794 and dropped == []

def test_lean_renderers_roundtrip_direct_cert():
    r = W.certify1(Q2)
    assert C.lean_cert(r['cert']).startswith('(.unfoldR [')
