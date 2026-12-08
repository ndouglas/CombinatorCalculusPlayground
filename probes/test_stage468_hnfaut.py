# Stage 468, Task 1 tests: the BEKW 2017 Fig. 14 automaton and the generator of Universality/HnfAut.lean (the table
# block) and Universality/HnfAut4092.lean (the whole file), probes/stage468_hnfaut.py.
#
# * regeneration is byte-identical with the files on disk;
# * the table as written is a model of the S rule (0 failures over 35^3 state triples) and (C1) holds (S, S x, S x y
#   never in state INF = 34, for all states x, y);
# * brute force over every S-term <= 9 leaves: a term with an hnf found by head reduction is not in INF, and a term in
#   INF has no hnf within 400 head steps (both classes non-empty);
# * the rejected (INF) set <= 11 leaves equals the stage413/R31 universe (stage444_deep `gen 11`: no hnf within 3,000
#   head steps), 4,092 terms.
import pytest

import stage444_deep as D
import stage468_hnfaut as G


@pytest.fixture(scope='module')
def universe11():
    return G.universe(11)


def test_table_shape():
    assert len(G.TAB) == G.N == 35 and all(len(r) == G.N for r in G.TAB)
    assert all(0 <= v < G.N for r in G.TAB for v in r)
    assert G.TAB[G.INF] == [G.INF] * G.N


def test_model_property():
    checked, bad = G.model_failures()
    assert (checked, bad) == (35 ** 3, [])


def test_c1():
    assert G.c1_failures() == []


def test_parse_and_lean_rendering():
    t = G.parse('S (S S S) S (S S S)')
    assert G.show(t) == 'S (S S S) S (S S S)'
    assert G.to_lean(t) == '(.app (.app (.app S (.app (.app S S) S)) S) (.app (.app S S) S))'
    assert G.to_lean(G.parse('S')) == 'S'


def test_head_reduction():
    assert G.head_hnf_steps(G.parse('S S S'), 10) == 0
    assert G.head_hnf_steps(G.parse('S S S S'), 10) == 1            # -> S S (S S)
    assert G.head_hnf_steps(G.parse('S (S S S) S (S S S)'), 400) is None


def test_brute_force_9():
    hnf = inf = 0
    for n in range(1, 10):
        for s in D.all_terms(n):
            t = G.parse(s)
            k = G.head_hnf_steps(t, 400)
            q = G.state(t)
            if k is not None:
                assert q != G.INF, s
                hnf += 1
            if q == G.INF:
                assert k is None, s
                inf += 1
    assert hnf > 0 and inf > 0 and hnf + inf == sum(len(D.all_terms(n)) for n in range(1, 10))


def test_rejected_11_is_the_universe(universe11):
    assert len(universe11) == 4092
    assert G.rejected(11) == universe11          # same terms, same (canonical) order


def test_table_block_on_disk():
    assert G.table_block_on_disk() == G.emit_table()


def test_4092_file_on_disk(universe11):
    with open(G.OUT4092) as f:
        assert f.read() == G.emit_4092(universe11)
