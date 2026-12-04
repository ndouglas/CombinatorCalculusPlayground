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
    H.freeze()   # 2026-12-03: scratch reduct nodes are dropped by reset(), not interned permanently
    old_budget = H.NODE_BUDGET
    H.NODE_BUDGET = 8_000_000   # 2026-12-03: ~2x the measured need (4,105,923 scratch nodes for 5000 head items, run alone)
    try:
        items = H.permanent_items(T0, 5000)   # 2026-12-03: was 20000 (13.8 GB peak); now 1.08 GB (2.5 GB at 8000)
        pred = E.predicted_stream(len(items))
        assert len(items) >= 600  # 2026-12-03: was 3000 at 20000 head items
        assert pred == items
    finally:
        H.reset()
        H.NODE_BUDGET = old_budget

def test_lean_literal_round_trip():
    assert E.lean_literal(H.app(H.S, H.app(H.S, H.S))) == "app S (app S S)"

def test_prefix_engines_chain():
    eng = E.prefix_engines()
    assert eng[0] == (0, T0)
    for m in range(6):   # at step s_m the reduct is engine_m over the first m items
        s_m, e = eng[m]
        assert E.head_steps(T0, s_m) == H.unspine([*H.spine(e), *E.PREFIX_ITEMS[:m][::-1]])
    for m in range(5):
        (s0, e0), (s1, e1) = eng[m], eng[m + 1]
        assert E.head_steps(e0, s1 - s0) == H.app(e1, E.PREFIX_ITEMS[m])
    s5, e5 = eng[5]
    assert E.head_steps(e5, 27 - s5) == H.app(E.sawA(1, 1), E.PREFIX_ITEMS[5])
