# Stage 567 tests: Q10 and C91 without `HnfOracle` and without `h14` in the kernel (Universality/OracleFree.lean,
# promoted from the reviewed R94 prototype in the reviewer's `h14`-free form). Guards: the module is imported by the
# root and by Audit.lean and imports only `Universality.C91` (so `NoArgSpiral` / `R93Spiral.h14` are not in its
# environment); the main statements take `TopTerm` and mention neither `HnfOracle` nor `ArgSpiral`; the local
# definitions are exactly `HasHnf`, `LoopChain`, `ext` (library notions are not redefined); every theorem of the module
# is pinned in Audit.lean with axioms within [propext, Quot.sound]; signature pins for `q10_iff_top`, `c91_top`,
# `q10_head_nn`; no sorry / native_decide / Classical / axiom / admit / #print / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'OracleFree.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.OracleFree\n'
MAIN = ('q10_terms_top', 'q10_iff_top', 'c91_top', 'q10_head_nn')
THEOREMS = ['em_hnf', 'hnf_shape', 'round_lift', 'round_zero', 'round_aux', 'round_nn', 'st_round', 'round_step',
            'ext_le', 'ext_succ', 'loop_chain', 'leafCount_S', 'loop_shrink', 'loop_chain_false', 'loop_false',
            'not34', 'q10_terms_top', 'q10_iff_top', 'q10_head_nn', 'c91_top', 'rank_le_7', 'c91_top_witness']


def src():
    return open(MOD).read()


def header(name):
    """Statement of theorem `name`, up to its `:=`."""
    s = src()
    i = s.index('\ntheorem %s ' % name)
    return s[i:].split(':=', 1)[0]


def test_module_imported():
    assert IMPORT in open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert IMPORT in open(AUDIT).read()
    assert re.search(r'^namespace R94$', src(), re.M)


def test_imports_only_c91():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.C91']
    code = re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', src(), flags=re.S))
    assert 'NoArgSpiral' not in code
    assert 'R93Spiral' not in code


def test_theorem_list():
    assert re.findall(r'^theorem (\S+)', src(), re.M) == THEOREMS


def test_main_statements_take_topterm_only():
    for n in MAIN:
        h = header(n)
        assert '(htop : TopTerm)' in h, n
        assert 'HnfOracle' not in h, n
        assert 'ArgSpiral' not in h, n
        assert not re.search(r'\(O :', h), n
    assert header('q10_iff_top').endswith(
        'theorem q10_iff_top (htop : TopTerm) : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) ')
    assert 'HnfAut.st t = HnfAut.st u' in header('c91_top')
    assert '¬¬ HasHnf t' in header('q10_head_nn')
    assert 'C91.HnfBisim.witness C91.witness_ctl.1' in src()


def test_no_oracle_or_h14_anywhere():
    code = re.sub(r'/-.*?-/', '', src(), flags=re.S)
    code = re.sub(r'--.*', '', code)
    assert 'HnfOracle' not in code
    assert 'ArgSpiral' not in code
    assert 'h14' not in code
    assert 'smallTerms' not in code


def test_local_definitions():
    s = src()
    assert re.findall(r'^(?:def|abbrev|inductive|structure) (\S+)', s, re.M) == ['HasHnf', 'LoopChain', 'ext']
    assert 'def HasHnf (t : Term) : Prop := ∃ w, HeadSteps t w ∧ spineLength w ≤ 2' in s


def test_pins():
    audit = open(AUDIT).read()
    for n in THEOREMS:
        full = 'R94.' + n
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(full), re.escape(full)), audit)
        assert m, full
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, full


def test_signature_pins():
    audit = open(AUDIT).read()
    assert 'example : TopTerm → ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) := R94.q10_iff_top\n' in audit
    assert ('example : ∀ {R : Term → Term → Prop}, TopTerm → C91.HnfBisim R → ∀ {t u : Term}, R t u →\n'
            '    HnfAut.st t = HnfAut.st u := @R94.c91_top\n') in audit
    assert 'example : TopTerm → ∀ {t : Term}, KFree t → HnfAut.st t ≠ 34 → ¬¬ R94.HasHnf t := @R94.q10_head_nn\n' in audit


def test_no_forbidden():
    s = src()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert not re.search(r'\b(by_contra|Decidable\.em)\b', s)
    assert '#print' not in s
    assert '_root_.' not in s
    assert not re.search(r'probes/prototypes|r94rev|NoH14', s)
    assert not re.search(r'^def \S+ : Term :=', s, re.M)
