# Stage 595 tests: C129K's bare reduction, S-exposure separation and the normal bare class in the kernel
# (Universality/MixedTwinBare.lean, promoted from the reviewed Stage 594 prototype R121Bare.lean and the reviewer's
# RevBadState). Guards: the module is imported by the root and by Audit.lean and imports only
# `Universality.MixedTwinSS`; every theorem of the module is pinned in Audit.lean with axioms within
# [propext, Quot.sound]; the headlines have Lean-side signature `example`s and the Prop definitions `rfl` pins;
# `iff_bare` / `c120mixedK_iff_bare` / `c120mixedAll_iff_bare` are iffs; the renames sx→sxB and Pure→PureL hold;
# every declaration name is new repo-wide; C129Kbare is a `Prop` definition that appears in theorem statements only as
# an explicit hypothesis or an iff side; the corrected reading of MixedTwin.C129K's docstring is stated (MixedTwin
# itself is not edited); the state-10 example is present; no sorry / native_decide / Classical / axiom / admit /
# #print / #eval / global notation / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'MixedTwinBare.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.MixedTwinBare\n'
MAIN = ('iff_bare', 'c120mixedK_iff_bare', 'c120mixedAll_iff_bare', 'c120mixedK_of_bare', 'c129Kbare_of_c129K',
        'pure_aux', 'not_joinable_of_sx', 'not_joinable_of_sxF', 'not_joinable_of_sxF_C121', 'not_joinable_of_spineC',
        'sx_route', 'sxF_route', 'bare_normal_sx', 'c129Kbare_normal', 'c129Kbare_on_normal', 'fillH_split',
        'toCtx_split', 'pure_split', 'Cn_hyps', 'Cn_fill_not_normal', 'Cn_sep', 'Cx_hyps', 'Cx_sep', 'Cs_split',
        'sss_lift', 'bad10_ft', 'bad10_notSS', 'bad10_st', 'bad10_labs')
RENAMED = {'sx': 'sxB', 'Pure': 'PureL'}
PROPS = ('C129Kbare',)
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
    assert re.search(r'^namespace MixedTwinBare$', src(), re.M)
    assert re.search(r'^end MixedTwinBare$', src(), re.M)


def test_imports_minimal():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.MixedTwinSS']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_iffs():
    assert ' : C120same ∧ C129K ↔ C120same ∧ C129Kbare' in header('iff_bare')
    assert ' : C120mixedK ↔ C120same ∧ C129Kbare' in header('c120mixedK_iff_bare')
    assert ' : MixedTwinSS.C120mixedAll ↔ C120same ∧ C129Kbare' in header('c120mixedAll_iff_bare')


def test_renames():
    names = set(re.findall(DECL, src(), re.M))
    for old, new in RENAMED.items():
        assert old not in names, old
        assert new in names, new
    assert not re.search(r"(?<![\w'.`])(sx|Pure)(?![\w'])", code())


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
    # probes/stage452_sets.py scans `^def NAME : Term := ...` across Universality/ and rejects duplicates
    assert not re.findall(r'^def (\w+) : Term := ', src(), re.M)


def test_props_only_as_hypotheses_or_iff_sides():
    s = src()
    for n in PROPS:
        assert re.search(r'^def %s : Prop :=$' % n, s, re.M), n
    allowed = {'pure_aux': '(hb : C129Kbare)', 'c120mixedK_of_bare': '(hb : C129Kbare) : C120mixedK',
               'c129Kbare_of_c129K': ' : C129K → C129Kbare',
               'iff_bare': ' : C120same ∧ C129K ↔ C120same ∧ C129Kbare',
               'c120mixedK_iff_bare': ' : C120mixedK ↔ C120same ∧ C129Kbare',
               'c120mixedAll_iff_bare': ' : MixedTwinSS.C120mixedAll ↔ C120same ∧ C129Kbare'}
    for n in theorems():
        h = header(n)
        if re.search(r'\bC129Kbare\b', h):
            assert n in allowed, n
            assert allowed[n] in h, n
    # MixedTwin's open Props only as explicit hypotheses or iff sides
    for n in theorems():
        h = header(n)
        if re.search(r'\b(C120mixedK|C120same|C129K|C120mixedAll|C121)\b', h):
            assert n in tuple(allowed) + ('not_joinable_of_sxF_C121',), n
    assert '(hc : JoinRhSuf.C121)' in header('not_joinable_of_sxF_C121')
    assert '(hsame : C120same)' in header('c120mixedK_of_bare')


def test_docstring_corrections():
    s = src()
    assert "Correction of `MixedTwin.C129K`'s docstring" in s
    assert 'is **not** proved' in s
    assert '10 ∉ `TwinElim.goodStates`' in s

def test_signature_examples():
    audit = open(AUDIT).read()
    stage = audit[audit.index('-- ## Stage 595'):]
    for n in ('iff_bare', 'c120mixedK_iff_bare', 'c120mixedAll_iff_bare', 'c120mixedK_of_bare', 'c129Kbare_of_c129K',
              'not_joinable_of_sx', 'c129Kbare_on_normal', 'sss_lift'):
        assert re.search(r':=\s+@MixedTwinBare\.%s\n' % re.escape(n), stage), n
    assert ('example : MixedTwin.C120same ∧ MixedTwin.C129K ↔ MixedTwin.C120same ∧ MixedTwinBare.C129Kbare := '
            '@MixedTwinBare.iff_bare\n') in stage
    assert ':= MixedTwinBare.bad10_st\n' in stage
    for n in PROPS + ('PureL', 'allBare'):
        assert re.search(r'^example : MixedTwinBare\.%s = [\s\S]*?:= rfl\n' % n, stage, re.M), n


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'MixedTwinBare.' + n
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
    for kw in ('#print', '#check', '#eval'):
        assert kw not in s
    assert not re.search(r'probes/prototypes|stage594|R121Proto|R121Rev', s)
    # K-free: no K in any statement or witness (only `Term` case splits mention `.K`; `KFree` is the K-freeness
    # predicate, used to discharge SpineBottom's hypotheses)
    assert not re.search(r'\bTerm\.K\b', code())
