# Stage 596 tests: the `S (S S) □` peel step in the kernel (Universality/MixedTwinPeel.lean, promoted from the reviewed
# Stage 595 prototype Peel3.lean and the reviewer's additions). Guards: the module is imported by the root and by
# Audit.lean and imports only `Universality.MixedTwinBare`; every theorem of the module is pinned in Audit.lean with
# axioms within [propext, Quot.sound]; the headlines have Lean-side signature `example`s and the Prop definitions `rfl`
# pins; `sss_split` / `c120mixedAll_iff3` / `c120mixed3_iff_same` / `c120mixed3_iff_bare` are iffs; the reviewer's
# non-vacuity witnesses (m2), general lifts (n2), tower M-values (n3) and the state-31 non-tower pair (m1) are present;
# every declaration name is new repo-wide; C120mixed3 is a `Prop` definition that appears in theorem statements only as
# an explicit hypothesis or an iff side; no sorry / native_decide / Classical / axiom / admit / #print / #eval / global
# notation / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'MixedTwinPeel.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.MixedTwinPeel\n'
MAIN = ('d_SSS1', 'hacc_wrap3', 'ssc_reduct', 'sss_reduct', 'sss_core', 'sss_split', 'fillH_wrap3', 'occursC_wrap3',
        'wt_wrap3', 'findSSS_some', 'findSSS_none', 'all3_aux', 'c120mixedAll_iff3', 'c120mixed3_iff_same',
        'c120mixed3_iff_bare', 'labs3_hyps', 'sss_branch', 'nested_findSS', 'ss_sss_disj', 'lift_left', 'lift_right',
        'tower_fix7', 'tower_m7', 'tower_wrapM', 'bad10_peel', 'bad10_peel_st', 'st31_ft', 'st31_st', 'st31_labs3')
PROPS = ('C120mixed3', 'Labs3', 'IsSSS')
DECL = r'^(?:theorem|def|abbrev|inductive|structure) (\S+)'


def src():
    return open(MOD).read()


def code():
    return re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', src(), flags=re.S))


def theorems():
    return re.findall(r'^theorem (\S+)', src(), re.M)


def header(name):
    """Statement of theorem `name`, up to its `:=` (or its first match arm)."""
    s = src()
    i = s.index("\ntheorem %s " % name)
    return re.split(r":=|\n  \|", s[i:], maxsplit=1)[0]


def test_module_imported():
    assert IMPORT in open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert IMPORT in open(AUDIT).read()
    assert re.search(r'^namespace MixedTwinPeel$', src(), re.M)
    assert re.search(r'^end MixedTwinPeel$', src(), re.M)


def test_imports_minimal():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.MixedTwinBare']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))
    assert 'q1_states' not in ts  # review nit: dropped in favour of MixedTwin.st_q1


def test_iffs():
    assert ' : MixedTwinSS.C120mixedAll ↔ C120mixed3' in header('c120mixedAll_iff3')
    assert ' : C120mixed3 ↔ MixedTwin.C120same ∧ MixedTwin.C129K' in header('c120mixed3_iff_same')
    assert ' : C120mixed3 ↔ MixedTwin.C120same ∧ MixedTwinBare.C129Kbare' in header('c120mixed3_iff_bare')
    assert 'FreeTwin (app (app S (app S S)) b) (app (app S (app S S)) b\') ↔ FreeTwin b b\'' in header('sss_split')


def test_reviewer_additions():
    assert 'findSSS' in header('sss_branch') and '= some 0' in header('sss_branch')
    assert '¬ Labs3' in header('sss_branch')
    assert 'FreeTwin (app (app S a) b) (app (app S a) b\')' in header('lift_left')
    assert 'FreeTwin (app (app S b) a) (app (app S b\') a)' in header('lift_right')
    assert 'CertAut.M.d 0 7 = 7' in header('tower_fix7')
    assert '∀ k,' in header('tower_wrapM')
    assert '= 31' in header('st31_st') and '31 ∉ TwinElim.goodStates' in header('st31_st')
    assert 'Labs3' in header('st31_labs3')
    assert re.search(r'^def p31a : Term :=\n  app \(app S \(app \(app S S\) MixedTwin\.q1a\)\) S$', src(), re.M)


def test_names_new_repo_wide():
    names = re.findall(DECL, src(), re.M)
    assert len(names) == len(set(names))
    for dirpath, _, files in os.walk(LIB):
        for f in files:
            p = os.path.join(dirpath, f)
            if not f.endswith('.lean') or p == MOD:
                continue
            other = set(re.findall(r'^(?:private )?(?:noncomputable )?' + DECL[1:], open(p).read(), re.M))
            assert not (set(names) & other), (p, set(names) & other)


def test_no_term_defs_for_stage452_scan():
    # probes/stage452_sets.py scans `^def NAME : Term := ...` (one line) across Universality/ and rejects duplicates
    assert not re.findall(r'^def (\w+) : Term := ', src(), re.M)


def test_props_only_as_hypotheses_or_iff_sides():
    s = src()
    for n in PROPS:
        assert re.search(r'^def %s .*: Prop :=' % n, s, re.M), n
    allowed = {'all3_aux': '(h : C120mixed3)', 'c120mixedAll_iff3': ' : MixedTwinSS.C120mixedAll ↔ C120mixed3',
               'c120mixed3_iff_same': ' : C120mixed3 ↔ ', 'c120mixed3_iff_bare': ' : C120mixed3 ↔ '}
    for n in theorems():
        h = header(n)
        if re.search(r'\bC120mixed3\b', h):
            assert n in allowed, n
            assert allowed[n] in h, n
        if re.search(r'\b(C120mixedK|C120same|C129K|C129Kbare|C120mixedAll|C121)\b', h):
            assert n in allowed, n


def test_docstring_states_residual():
    s = src()
    assert 'A residual non-tower bad state' in s
    assert 'so a tower peel alone does not' in s
    assert 'does not transfer to C129Kbare' in s


def test_signature_examples():
    audit = open(AUDIT).read()
    stage = audit[audit.index('-- ## Stage 596'):]
    for n in ('c120mixedAll_iff3', 'c120mixed3_iff_same', 'c120mixed3_iff_bare', 'sss_split', 'hacc_wrap3',
              'lift_left', 'lift_right', 'tower_wrapM'):
        assert re.search(r':=\s+@MixedTwinPeel\.%s\n' % re.escape(n), stage), n
    for n in ('labs3_hyps', 'st31_st', 'st31_ft', 'st31_labs3', 'tower_fix7'):
        assert re.search(r':=\s+MixedTwinPeel\.%s\n' % re.escape(n), stage), n
    for n in PROPS + ('p31a', 'p31b'):
        assert re.search(r'^example : MixedTwinPeel\.%s =[\s\S]*?:= ?\n?\s*rfl\n' % n, stage, re.M), n


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'MixedTwinPeel.' + n
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(full), re.escape(full)), audit)
        assert m, full
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, full


def test_no_forbidden():
    s = src()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert not re.search(r'\b(by_contra|Decidable\.em|macro|instance)\b', code())
    assert not re.search(r'^(?!local )\S*\s*(notation|infixl?|infixr|prefix|postfix)\b', code(), re.M)
    assert not re.search(r'^(attribute|set_option (?!autoImplicit false))', s, re.M)
    assert 'decide +kernel' not in s
    for kw in ('#print', '#check', '#eval'):
        assert kw not in s
    assert not re.search(r'probes/prototypes|stage595|Peel3Rev|namespace Peel3', s)
    assert not re.search(r'\bTerm\.K\b|\.K\b', code())
