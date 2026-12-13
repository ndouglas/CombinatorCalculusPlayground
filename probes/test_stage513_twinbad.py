# Stage 513 tests: the table facts behind TwinBad.lean (tower st-chain, R59 §1.1 / §1.4(a)).
# BEKW (`HnfAut.tab`, read from HnfAut.lean): st U_m = min(m, 5); row 5 constant 10; the st-chain plateaus at (34, 34)
# after exactly 7 steps; chains of lengths m <= 4 and n != m never agree at all 35 start states. Mutation tests: one
# perturbed entry makes `check` fail. Drift test: the Lean constants (plateau 7, short lengths <= 4) match.
# `sep_failures` re-implements the Lean `sepCheck`; `sep_by_sets` is a second formulation (see the module header).
import copy, os, re
import stage511_twineq as E
import stage513_twinbad as B

def table():
    return E.load_bekw()

def test_tower_states():
    T = table()
    assert [E.bst(T, B.tower(m)) for m in range(9)] == [0, 1, 2, 3, 4, 5, 5, 5, 5]

def test_row5_constant_10():
    T = table()
    assert {E.bd(T, 5, s) for s in range(35)} == {10}

def test_plateau_is_7():
    T = table()
    assert B.plateau_len(lambda a, b: E.bd(T, a, b)) == 7

def test_separation_holds():
    T = table()
    assert B.sep_failures(lambda a, b: E.bd(T, a, b)) == []

def test_separation_set_formulation():
    # the second formulation (per-length vector sets, lengths <= 12, no plateau shortcut) agrees
    T = table()
    assert B.sep_by_sets(lambda a, b: E.bd(T, a, b)) == []

def test_set_formulation_detects_coincidence():
    T2 = [[34] * 35 for _ in range(35)]
    assert (1, 2) in B.sep_by_sets(lambda a, b: E.bd(T2, a, b))

def test_long_lengths_do_coincide():
    # the bound 5 is sharp in the sense that lengths 5, 6, 7 do share chain vectors (the plateau)
    T = table()
    d = lambda a, b: E.bd(T, a, b)
    assert any(B.vec(d, b1, 5) == B.vec(d, b2, 6) for b1 in range(35) for b2 in range(35))

def test_check_passes():
    assert B.check(table()) == []

def test_mutation_d03():
    T = table(); T2 = copy.deepcopy(T); T2[0][3] = 3
    assert any('min(m, 5)' in f for f in B.check(T2))

def test_mutation_row5():
    T = table(); T2 = copy.deepcopy(T); T2[5][7] = 9
    assert any('row 5' in f for f in B.check(T2))

def test_mutation_plateau():
    # d(34, 34) := 33 breaks the absorbing plateau
    T = table(); T2 = copy.deepcopy(T); T2[34][34] = 33
    assert any('plateau' in f for f in B.check(T2))

def test_mutation_d04():
    # d(0, 4) := 4 makes st U_m = 4 for m >= 4 (the tower fact fails)
    T = table(); T2 = copy.deepcopy(T); T2[0][4] = 4
    assert any('min(m, 5)' in f for f in B.check(T2))

def test_separation_detects_coincidence():
    # sep_failures is not vacuous: an all-34 table makes every chain (34, 34) from length 1 on, so lengths 1 and 2 coincide
    T2 = [[34] * 35 for _ in range(35)]
    assert (1, 0, 2, 0) in B.sep_failures(lambda a, b: E.bd(T2, a, b))

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground', 'Universality',
                    'TwinBad.lean')

def test_lean_constants_no_drift():
    src = open(LEAN).read()
    assert 'chain b s 7 == (34, 34)' in src
    assert re.search(r'allBelow 8 fun n => n == m', src)
    assert all('theorem sepCheck_%d : sepCheck %d = true' % (k, k) in src for k in range(B.SEP_MAX_SHORT + 1))

def test_cli(capsys):
    assert B.main(['check']) == 0
    assert 'OK' in capsys.readouterr().out
    assert B.main(['bogus']) == 2
