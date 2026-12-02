import os, sys
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage431_engine as E

T0 = parse("S S S (S (S S)) (S (S S)) S")

@pytest.fixture(autouse=True)
def unfrozen():
    # test_poolguard::test_stage416_classify_resets calls H.init, which freezes the term table (BASE > 0); every later
    # app() then counts scratch nodes against a 20M budget and the 20000-step stream test raised BudgetExceeded.
    # The engine terms are permanent, so intern them in the unfrozen table.
    H.BASE[0] = 0

def test_refill_is_one_head_step():
    for b in range(0, 60):
        assert H.head_step(E.sawR(b)) == E.sawA(b + 1, b + 1)

def test_countdown_round_is_three_head_steps():
    for b in range(0, 60):
        for k in range(0, b + 2):
            assert E.head_steps(E.sawA(k + 1, b), 3) == H.app(E.sawA(k, b), E.sawItem(k, b))

def test_bottom_round_is_three_head_steps():
    for b in range(0, 60):
        assert E.head_steps(E.sawA(0, b), 3) == H.app(E.sawR(b), E.sawItemR(b))

def test_prefix_is_26_head_steps_over_six_items():
    t = E.head_steps(T0, 26)
    sp = H.spine(t)
    assert H.unspine(sp[:-6]) == E.sawR(0)
    assert sp[-6:][::-1] == E.PREFIX_ITEMS   # bottom first

def test_predicted_stream_matches_concrete_stream():
    items = H.permanent_items(T0, 20000)
    pred = E.predicted_stream(len(items))
    assert len(items) >= 3000
    assert pred == items

def test_lean_literal_round_trip():
    assert E.lean_literal(H.app(H.S, H.app(H.S, H.S))) == "app S (app S S)"
