# probes/test_stage434_certs.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage434_certs as C
import stage433_engine2 as E

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120

HOLD = 'S (S (S (S S))) S'
COMP = 'S S S (S (S S) (S S))'

def test_ys_table_has_40_distinct_y_summing_to_1101():
    t = C.ys_table()
    assert len(t) == 40 and sum(n for _, n in t) == 1101

def test_sym_round_matches_stage433():
    ry, l = C.sym_round(HOLD)
    assert ry == 6 and [C.sym_lean_v(x) for x in l] == [
        "W", "app (app Z (app S Z)) W", "app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W"]
    ry, l = C.sym_round(COMP)
    assert ry == 13 and len(l) == 5

def test_slots_of_the_two_instances():
    assert C.slots(C.sym_round(HOLD)[1])[:2] == (0, 1)
    assert C.slots(C.sym_round(COMP)[1])[:2] == (4, 0)

def test_certify_reproduces_stage433_at_slot_zero():
    for y in (HOLD, COMP):
        r = C.certify(y)
        assert r['ok'] and all(s == 0 for s, _ in r['certs'].values())

def test_check_cert_rejects_a_wrong_certificate():
    r = C.certify(HOLD); ry, l = C.sym_round(HOLD)
    s, cert = r['certs'][1]
    x, xp = C.left_slot(l, s), C.right_slot(l, s + 1)
    assert C.check_cert(C.sym_parse(HOLD), l, 7, x, xp, cert)
    assert not C.check_cert(C.sym_parse(HOLD), l, 7, x, xp, ('arity',))

def test_thirty_nine_of_forty_y_certified():
    rs = {y: C.certify(y) for y, _ in C.ys_table()}
    failing = [y for y, r in rs.items() if not r['ok']]
    assert failing == ['S S (S S (S (S S) (S S)))']
    assert all(r['q'] >= 3 for y, r in rs.items() if r['ok'])

def test_per_d_slot_choice_is_needed_for_the_q5_y():
    r = C.certify('S (S (S S S)) S (S S)')
    assert r['ok'] and r['certs'][3][0] == 1

def test_term_table_prefixes_verify():
    t = C.term_table()
    assert len(t) == 1101
    kept = [r for r in t if r['ok']]
    assert len(kept) >= 1050
    assert all(r['s0'][1] >= 1 for r in kept)
    # The 3000-step reductions below intern tens of millions of nodes if kept; freeze the table's terms and
    # drop each sample's scratch nodes afterwards (peak was 6.9 GB for this test alone, 2026-12-03).
    H.freeze()
    for r in kept[::6][:200]:   # a 200-term sample, full stream comparison
        items = H.permanent_items(parse(r['term']), 3000)
        y = parse(r['y']); ry = C.sym_round(r['y'])[0]
        assert E.predicted_stream(r['pre'], r['s0'], len(items), y, ry) == items
        H.reset()

def test_lean_renderers():
    assert C.lean_sterm(C.sym_parse('S v0')) == "(.app .S (.var 0))"
    assert C.lean_cert(('peel', 1, ('arity',))) == "(.peel 1 .arity)"
    assert C.lean_cert(('unfoldL', [('hnfVsDiv',)])) == "(.unfoldL [.hnfVsDiv])"
