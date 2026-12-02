import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "20"); os.environ.setdefault("HC_LZ_HORIZON", "200")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pytest
import stage416_hc as H
import stage431_reading as R

@pytest.fixture(autouse=True)
def unfrozen():
    # test_poolguard freezes the term table (BASE > 0); later app() calls would count scratch nodes against a budget.
    H.BASE[0] = 0

def test_consecutive_items_of_cycle_8_separate_within_budget():
    r = R.reading_table(8, 7, 6)
    assert r["depth"] is not None and r["depth"] <= 6
    assert r["kinds"][0] != r["kinds"][1]
    assert len(r["nodes_t"]) == r["depth"] + 1

def test_kinds_differ_soundness_rule():
    assert not R.kinds_differ(('L', 3), ('L', 5))
    assert R.kinds_differ(('H', 2), ('H', 3))
    assert R.kinds_differ(('H', 2), ('L', 1))
    assert R.kinds_differ(('N', 1), ('N', 2))
