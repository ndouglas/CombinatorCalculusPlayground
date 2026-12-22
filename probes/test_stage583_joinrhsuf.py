# Stage 583 tests: C60 / rh-SUF for joinable (free-atom) twin pairs up to one residual shape, in the kernel
# (Universality/JoinRhSuf.lean, promoted from the reviewed R109 prototype of Stage 582). Guards: the module is imported
# by the root and by Audit.lean and imports only `Universality.TwinOmega`; every theorem of the module is pinned in
# Audit.lean with axioms within [propext, Quot.sound]; the headline and corollaries have Lean-side signature `example`s;
# the port nit is applied (`rsub_side` present, `side` absent); C121 is a `Prop` definition that appears in theorem
# statements only as an explicit hypothesis `(hc : C121)`; no sorry / native_decide / Classical / axiom / admit /
# #print / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'JoinRhSuf.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.JoinRhSuf\n'
MAIN = ('chain_of_rsub_join', 'not_chain_of_nf', 'not_chain_of_nf\'', 'rsub_side', 'rhSuf_or_sabExt',
        'rhSuf_of_freeTwin', 'rhSuf_of_freeTwin_nf', 'joinable_iff_Hacc_on_FH_freeTwin', 'rhSuf_of_C121',
        'joinable_iff_Hacc_on_C121', 'q1_freeTwin', 'p1_freeTwin', 'q1_rhSuf', 'p1_rhSuf', 'q1_joinable_iff',
        'kappa_freeTwin', 'kappa_rhSuf_nf', 'hC_witness', 'q1_joinable_hole_S', 'sabExt_inhabited', 'c121_at_q1_p1')


def src():
    return open(MOD).read()


def code():
    return re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', src(), flags=re.S))


def theorems():
    return re.findall(r'^theorem (\S+)', src(), re.M)


def header(name):
    """Statement of theorem `name`, up to its `:=`."""
    s = src()
    i = s.index('\ntheorem %s ' % name)
    return s[i:].split(':=', 1)[0]


def test_module_imported():
    assert IMPORT in open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert IMPORT in open(AUDIT).read()
    assert re.search(r'^namespace JoinRhSuf$', src(), re.M)
    assert re.search(r'^end JoinRhSuf$', src(), re.M)


def test_imports_only_twinomega():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.TwinOmega']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_local_definitions():
    defs = re.findall(r'^(?:def|abbrev|inductive|structure) (\S+)', src(), re.M)
    assert defs == ['SabExt', 'NoNf', 'C121', 'r109X₀']
    assert 'def C121 : Prop := ∀ τ₁ τ₂ : Term, TwinEQ.FreeTwin τ₁ τ₂ → ¬ SabExt τ₁ τ₂\n' in src()


def test_port_rename():
    assert '\ntheorem rsub_side ' in src()
    assert not re.search(r'\bside\b', code())
    assert 'R109Proto' not in code()


def test_c121_only_as_explicit_hypothesis():
    for n in theorems():
        h = header(n)
        if re.search(r'\bC121\b', h):
            assert n in ('rhSuf_of_C121', 'joinable_iff_Hacc_on_C121'), n
            assert re.findall(r'\bC121\b', h) == ['C121'], n
            assert '(hc : C121)' in h, n
    assert header('rhSuf_or_sabExt') == (
        '\ntheorem rhSuf_or_sabExt {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) :\n'
        '    TwinFinalHit.RhSuf τ₁ τ₂ ∨ ((SabExt τ₁ τ₂ ∨ SabExt τ₂ τ₁) ∧ NoNf τ₁ ∧ NoNf τ₂) ')


def test_signature_examples():
    audit = open(AUDIT).read()
    stage583 = audit[audit.index('-- ## Stage 583'):]
    for n in ('rhSuf_or_sabExt', 'rhSuf_of_freeTwin', 'rhSuf_of_freeTwin_nf', 'joinable_iff_Hacc_on_FH_freeTwin',
              'rhSuf_of_C121', 'joinable_iff_Hacc_on_C121'):
        assert re.search(r'^example : [^@]*@JoinRhSuf\.%s\n' % re.escape(n), stage583, re.M), n
    assert ('example : ∀ {τ₁ τ₂ : Term}, TwinEQ.FreeTwin τ₁ τ₂ →\n'
            '    TwinFinalHit.RhSuf τ₁ τ₂ ∨ ((JoinRhSuf.SabExt τ₁ τ₂ ∨ JoinRhSuf.SabExt τ₂ τ₁) ∧ JoinRhSuf.NoNf τ₁ ∧\n'
            '      JoinRhSuf.NoNf τ₂) := @JoinRhSuf.rhSuf_or_sabExt\n') in audit
    assert 'example : JoinRhSuf.C121 = ∀ τ₁ τ₂ : Term, TwinEQ.FreeTwin τ₁ τ₂ → ¬ JoinRhSuf.SabExt τ₁ τ₂ := rfl\n' in audit


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'JoinRhSuf.' + n
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(full), re.escape(full)), audit)
        assert m, full
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, full


def test_no_forbidden():
    s = src()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert not re.search(r'\b(by_contra|Decidable\.em|macro|notation|instance)\b', code())
    assert not re.search(r'^(attribute|set_option (?!autoImplicit false))', s, re.M)
    assert '#print' not in s
    assert '#check' not in s
    assert not re.search(r'probes/prototypes|R109RhSuf|stage582', s)
