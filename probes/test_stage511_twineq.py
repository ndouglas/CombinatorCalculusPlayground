# Stage 511 tests: the table facts behind the generic twin layer (Lean: Universality/TwinEQ.lean).
# BEKW (`HnfAut.tab`, read from HnfAut.lean): arity-1 rows are injective except rows 23 = 34; 35 realisers; arity-2
# classes. M (`CertAut.mrows`, read from CertAut.lean): closed values {0, 2, 4, 6, 7, 9, 10, 11}; no application of
# closed values gives 0; M(S a b) = 4 for a != S; M(S S b) in {4, 7, 9, 10}; rows of 4, 7, 9, 10 distinct; row 1 = row 4.
# Mutation tests: perturbing one table entry makes `check` fail. Drift test: the realisers in TwinEQ.lean are the
# ones this module generates.
import copy, os
import stage511_twineq as E

def tabs():
    return E.load_bekw(), E.load_m()

def test_bekw_parsed_shape():
    T, _ = tabs()
    assert len(T) == 35 and all(len(r) == 35 for r in T)
    assert E.bd(T, 0, 0) == 1 and E.bd(T, 34, 5) == 34

def test_m_parsed_shape():
    _, MR = tabs()
    assert len(MR) == 40
    assert all(E.md(MR, a, b) < 40 for a in range(40) for b in range(40))

def test_bekw_arity1_row_classes():
    T, _ = tabs()
    assert E.row_classes(lambda a, b: E.bd(T, a, b), 35, 1) == [(23, 34)]

def test_bekw_arity2_row_classes():
    T, _ = tabs()
    assert E.row_classes(lambda a, b: E.bd(T, a, b), 35, 2) == [(8, 29, 32), (9, 22), (10, 23, 24, 25, 33, 34)]

def test_realisers_cover_all_states():
    T, _ = tabs()
    rz = E.realisers(T)
    assert sorted(rz) == list(range(35))
    assert all(E.bst(T, t) == s for s, t in rz.items())
    assert rz[0] == 'S'

def test_st_ne_34_rows_injective():
    # the Lean form: rows of distinct states < 34 differ
    T, _ = tabs()
    assert E.inj_below_34(T)

def test_m_closed_values():
    _, MR = tabs()
    assert sorted(E.m_closed(MR)) == [0, 2, 4, 6, 7, 9, 10, 11]

def test_m_zero_not_produced():
    _, MR = tabs()
    R = E.m_closed(MR)
    assert all(E.md(MR, a, b) != 0 for a in R for b in R)

def test_m_Sab_is_4():
    _, MR = tabs()
    R = E.m_closed(MR)
    assert {E.md(MR, E.md(MR, 0, a), b) for a in R - {0} for b in R} == {4}

def test_m_SSb_values_and_rows():
    _, MR = tabs()
    R = E.m_closed(MR)
    assert {E.md(MR, E.md(MR, 0, 0), b) for b in R} == {4, 7, 9, 10}
    assert len({E.mrow(MR, m) for m in (4, 7, 9, 10)}) == 4
    assert E.mrow(MR, 1) == E.mrow(MR, 4)

def test_m_row1_class_among_closed_is_4():
    _, MR = tabs()
    assert [m for m in sorted(E.m_closed(MR)) if E.mrow(MR, m) == E.mrow(MR, 1)] == [4]

def test_schema_sides_have_m4():
    _, MR = tabs()
    for name, t in E.schema_sides():
        assert E.mterm(MR, t) == 4, name

def test_check_passes():
    T, MR = tabs()
    assert E.check(T, MR) == []

def test_mutation_bekw_row23_detected():
    # makes the table MORE injective (rows 23 and 34 stop coinciding): a change the check detects, not a broken fact
    T, MR = tabs()
    T2 = copy.deepcopy(T); T2[23][0] = 33
    assert E.check(T2, MR) != []

def test_mutation_bekw_rows_5_6_merge_breaks_injectivity():
    # a fact Lean relies on (`injCheck`): make row 5 equal to row 6
    T, MR = tabs()
    T2 = copy.deepcopy(T); T2[5] = list(T2[6])
    assert not E.inj_below_34(T2)
    assert any('below 34 not injective' in f for f in E.check(T2, MR))

def test_mutation_unrealised_state_breaks_coverage():
    # a fact Lean relies on (`rzCheck`): redirect every entry 33 to 32, so state 33 has no realiser
    T, MR = tabs()
    T2 = [[32 if v == 33 else v for v in row] for row in T]
    assert 33 not in E.realisers(T2)
    assert any('not every state realised' in f for f in E.check(T2, MR))

def test_mutation_m_closed_values_change():
    # the cv closure Lean relies on (`cvCheck`): make M(S S) = M(0, 0) leave the closed set
    T, MR = tabs()
    MR2 = E.set_md(MR, 0, 0, 13)
    assert sorted(E.m_closed(MR2)) != [0, 2, 4, 6, 7, 9, 10, 11]
    assert any('M closed values' in f for f in E.check(T, MR2))

def test_mutation_bekw_row_merge():
    # rows 10 and 17 differ only at column 0, so copying that entry merges them (breaks injectivity)
    T, MR = tabs()
    T2 = copy.deepcopy(T); T2[17][0] = T2[10][0]
    assert any('arity-1' in f for f in E.check(T2, MR))

def test_mutation_m_row1():
    T, MR = tabs()
    MR2 = E.set_md(MR, 1, 5, (E.md(MR, 1, 5) + 1) % 40)
    assert any('row 1' in f for f in E.check(T, MR2))

def test_mutation_m_Sab():
    T, MR = tabs()
    a = E.md(MR, 0, 2)                    # M(S x) for M(x) = 2
    MR2 = E.set_md(MR, a, 0, 7)           # M(S x S) := 7
    assert E.check(T, MR2) != []

def test_mutation_m_zero_produced():
    T, MR = tabs()
    MR2 = E.set_md(MR, 2, 2, 0)
    assert E.check(T, MR2) != []

def test_set_md_roundtrip():
    _, MR = tabs()
    MR2 = E.set_md(MR, 7, 3, 11)
    assert E.md(MR2, 7, 3) == 11 and E.md(MR2, 7, 4) == E.md(MR, 7, 4) and E.md(MR2, 6, 3) == E.md(MR, 6, 3)

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground', 'Universality',
                    'TwinEQ.lean')

def test_lean_realisers_no_drift():
    T, _ = tabs()
    src = open(LEAN).read()
    i = src.index('-- BEGIN rz'); j = src.index('-- END rz')
    assert src[i:j].strip().splitlines()[1:] == E.lean_realisers(T)

def test_cli(capsys):
    assert E.main(['check']) == 0
    assert 'OK' in capsys.readouterr().out
    assert E.main(['bogus']) == 2
