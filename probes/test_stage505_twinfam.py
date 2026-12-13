# Stage 505 tests: the three parametric twin families T(X), U(y), V(z) of R54 (Lean: Universality/TwinFamilies.lean).
# The family laws are checked symbolically (parameter X and argument v both free atoms), against the instances P1-P4 of
# Twins.lean, and concretely for every normal parameter <= 5 leaves. The symbolic contraction path list is replayed on every
# normal parameter <= 4 leaves (evidence that the paths stay in the fixed prefix; the kernel proof is generic in X), and
# the `refine` chains in TwinFamilies.lean are checked to be exactly the emitter's output (drift test).
import os, re
import stage442_twins as T
import stage505_twinfam as F

NF = {
    'T': 'v (v (S v) (X v (S v))) (X v (S v) (v (S v) (X v (S v))))',
    'U': 'v (S v) (X (S v) (v (S v))) (v (X (S v) (v (S v))) (v (S v) (X (S v) (v (S v)))))',
    'V': 'X v (S S v) (v (S S v) (X v (S S v))) (v (X v (S S v)) (v (S S v) (X v (S S v))))',
}

def test_symbolic_law_side1():
    for fam in F.FAMILIES:
        assert F.side_nf(fam, 0) == T.P(NF[fam]), fam

def test_symbolic_law_side2():
    for fam in F.FAMILIES:
        assert F.side_nf(fam, 1) == T.P(NF[fam]), fam

def test_family_nf_template_matches():
    for fam in F.FAMILIES:
        assert F.family_nf(fam) == T.P(NF[fam]), fam

def test_instances_recover_P1_to_P4():
    assert F.instance('T', 'S') == (T.P('S (S (S S) S) (S S S)'), T.P('S (S S (S S S)) (S (S S S) S)'))
    assert F.instance('T', T.P('S S')) == (T.P('S (S (S S) S) (S (S S) S)'),
                                           T.P('S (S S (S (S S) S)) (S (S S (S S)) S)'))
    assert F.instance('U', 'S') == (T.P('S (S (S (S S)) S) (S (S S) S)'),
                                    T.P('S (S (S S (S S)) S) (S (S (S S S)) S)'))
    assert F.instance('V', 'S') == (T.P('S (S (S S) (S S)) (S S (S S))'),
                                    T.P('S (S (S S) (S S (S S))) (S (S S S) (S S))'))

def test_bare_twins_distinct_symbolically():
    for fam in F.FAMILIES:
        a, b = F.instance(fam, 'X')
        assert a != b, fam

def test_bare_twins_normal_for_normal_parameter():
    for fam in F.FAMILIES:
        for x in F.normal_params(5):
            for y in F.instance(fam, x):
                assert T.step(y) is None, (fam, T.show(x))

def test_concrete_instances_join():
    for fam in F.FAMILIES:
        for x in F.normal_params(5):
            assert F.concrete_join(fam, x), (fam, T.show(x))

def test_chain_is_generic():
    # the symbolic leftmost-outermost path list replays on every concrete parameter and lands on the substituted nf
    for fam in F.FAMILIES:
        for side in (0, 1):
            paths = F.lo_paths(T.app(F.instance(fam, 'X')[side], 'v'))
            for x in F.normal_params(4):
                t = F.replay(T.app(F.instance(fam, x)[side], 'v'), paths)
                assert t == F.subst(F.family_nf(fam), 'X', x), (fam, side, T.show(x))

def test_chain_lengths():
    assert {fam: tuple(len(F.lo_paths(T.app(F.instance(fam, 'X')[s], 'v'))) for s in (0, 1)) for fam in F.FAMILIES} \
        == F.CHAIN_LENGTHS

def test_lean_chain_format():
    lines = F.lean_chain(T.app(F.instance('T', 'X')[0], 'v'))
    assert lines[0] == 'refine Steps.tail (Step.S_red _ _ _) ?_'
    assert lines[-1] == 'exact Steps.refl _'

LEAN = os.path.join(os.path.dirname(__file__), '..', 'CombinatorCalculusPlayground', 'Universality', 'TwinFamilies.lean')

def test_lean_chains_match_emitter():
    src = open(LEAN).read()
    for fam in F.FAMILIES:
        for side in (0, 1):
            m = re.search(r'theorem %s%s_app \(X a : Term\).*?:= by\n(.*?exact Steps\.refl _)' % (fam, '₁₂'[side]), src, re.S)
            assert m, (fam, side)
            got = [l.strip() for l in m.group(1).splitlines()]
            assert got == F.lean_chain(T.app(F.instance(fam, 'X')[side], 'v')), (fam, side)

def test_cli_without_args_prints_usage(capsys):
    assert F.main([]) == 2
    assert 'usage' in capsys.readouterr().err
