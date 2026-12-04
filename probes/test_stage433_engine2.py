# probes/test_stage433_engine2.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage433_engine2 as E

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0   # as in test_stage431_engine: the engine terms are permanent
    # the kind table is window-dependent; test_stage431_reading sets a 20-item window at collection time, so pin ours
    old = (H.LZ_ITEMS, H.LZ_HORIZON)
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    yield
    H.LZ_ITEMS, H.LZ_HORIZON = old

YS = [(E.HOLD_Y, 6, 3), (E.COMP_Y, 13, 5)]

def test_round_property_symbolic():
    for ys, ry, q in YS:
        steps, items = E.sym_round(ys)
        assert steps == ry and len(items) == q

def test_round_property_hold_out_literal():
    _, items = E.sym_round(E.HOLD_Y)
    assert [E.sym_lean(t) for t in items] == [
        "W", "app (app Z (app S Z)) W",
        "app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W"]

def test_round_property_companion_slot_shapes():
    _, items = E.sym_round(E.COMP_Y)
    assert E.sym_lean(items[0]) == "app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)"
    assert E.sym_lean(items[4]) == "W"
    assert E.sym_lean(items[3]) == "app (app Z (app (app S (app (app S (app S S)) (app S S))) Z)) " + "(" + E.sym_lean(items[0]) + ")"

def test_symbolic_round_instantiates_to_concrete_block():
    for ys, ry, q in YS:
        y = parse(ys); _, items = E.sym_round(ys)
        for b in range(0, 6):
            for j in range(0, b + 3):
                Z = E.F(j, b, y); W = E.W(b, y, Z)
                assert [E.instantiate(t, Z, W) for t in items] == E.block(j, b, y, ry)

def test_engine_round_is_four_steps_then_y():
    for ys, ry, q in YS:
        y = parse(ys)
        for b in range(0, 30):
            for j in range(0, b + 3):
                t = E.head_steps(E.F(j + 1, b, y), 4)
                assert t == H.app(H.app(y, E.F(j, b, y)), E.W(b, y, E.F(j, b, y)))

def test_reset_is_one_step():
    for ys, _, _ in YS:
        y = parse(ys)
        for b in range(0, 60):
            assert H.head_step(E.F(0, b, y)) == E.F(b + 2, b + 1, y)

def test_prefixes():
    y = parse(E.HOLD_Y); t = E.head_steps(parse(E.HOLD_T), 6)
    assert H.spine(t)[:-1] == H.spine(E.F(2, 1, y)) and len(E.HOLD_PREFIX) == 1
    y = parse(E.COMP_Y)
    assert E.head_steps(parse(E.COMP_T), 2) == E.F(1, 0, y) and E.COMP_PREFIX == []

def test_predicted_stream_matches_concrete_stream():
    for ts, ys, ry, s0, prefix in [(E.HOLD_T, E.HOLD_Y, 6, (1, 1), E.HOLD_PREFIX),
                                    (E.COMP_T, E.COMP_Y, 13, (0, 0), E.COMP_PREFIX)]:
        t0, y0 = parse(ts), parse(ys)
        H.freeze()   # 2026-12-03: scratch reduct nodes are dropped by reset(), once per term after the whole reduction; the peak is bounded by the reduced K (9000 -> 5000), not by freeze/reset (6.9 GB peak before)
        try:
            items = H.permanent_items(t0, 5000)   # 2026-12-03: was 9000 (6.9 GB file peak; 3.3 GB even with freeze/reset); now 1.22 GB
            assert len(items) >= 600   # 2026-12-03: was 1000 at 9000 head items (~1300 items); 5000 head items give ~700
            assert E.predicted_stream(prefix, s0, len(items), y0, ry) == items
        finally:
            H.reset()

def test_kind_table_hold_out():
    y = parse(E.HOLD_Y); k = E.kinds_table(y, 6, 3, 2)
    assert [row[1][0] for row in k] == ['L', 'H', 'H'] and k[1][1] == ('H', 1) and k[2][1] == ('H', 2)

def test_kind_table_companion():
    y = parse(E.COMP_Y); k = E.kinds_table(y, 13, 3, 2)
    assert [row[0] for row in k] == [('H', 2), ('L', 12), ('L', 12), ('L', 12), ('L', 12)]

def test_reading_sanity():
    for ys, ry, q in YS:
        y = parse(ys)
        l = E.block(3, 2, y, ry); lp = E.block(5, 3, y, ry)
        for d in range(1, q):
            assert H.lazy_compare(l[0], lp[d], 1000)[0] == 'differs'
        Z, Zp = E.F(2, 2, y), E.F(4, 3, y)
        assert H.lazy_compare(Z, H.app(Zp, E.W(2, y, Zp)), 1000)[0] == 'differs'
        for b in range(0, 3):
            assert H.lazy_compare(E.W(b, y, E.F(1, b, y)), E.W(b + 1, y, E.F(1, b + 1, y)), 20000)[0] == 'differs'
        assert H.lazy_compare(E.F(2, 1, y), E.F(1, 1, y), 20000)[0] == 'differs'
