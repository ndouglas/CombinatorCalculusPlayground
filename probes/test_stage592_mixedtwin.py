# Stage 592 tests: the mixed-pair part of C120, two labels and any number of labels, in the kernel
# (Universality/MixedTwin.lean, promoted from the reviewed prototypes R117 (Stage 590), the R117 reviewer's `mT4_side`
# and R118 (Stage 591) with the R118 reviewer's `CB_hyps`). Guards: the module is imported by the root and by
# Audit.lean and imports only `Universality.RightPath` and `Universality.TwinMHThetaCerts0`; every theorem of the module
# is pinned in Audit.lean with axioms within [propext, Quot.sound]; the headlines have Lean-side signature `example`s;
# the deduplication holds (one `mT4_side`, no R117 `mv2` layer) and the library clashes are renamed (`sub`, `E1`, `E2`,
# `triv_fwd` absent; `lsub`, `C3E1`, `C3E2`, `c129K_of_c120mixedK` present); every declaration name is new repo-wide;
# C120mixedK / C120same / C129K are `Prop` definitions that appear in theorem statements only as explicit hypotheses or
# iff sides; no sorry / native_decide / Classical / axiom / admit / #print / #eval / global notation / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'MixedTwin.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.MixedTwin\n'
MAIN = ('mT4_side', 'mixed_iff_same', 'c120mixed_applied', 'c120mixedK_iff', 'c120mixedK_of', 'c129K_of_c120mixedK',
        'reduce_aux', 'elim_step', 'elim_left', 'elim_right', 'hacc_sub', 'hacc_dctx', 'dctx_eq', 'hacc_closed',
        'fillH_sub_gOf', 'mixed_reduce', 'mixed_joinable_iff_Hacc', 'mixed_freeTwin_iff_Hacc',
        'mixed_freeTwin_iff_Hacc_C122', 'c120mixed_of_c43', 'mixed_E7_applied', 'mh_sep_freeTwin', 'th_sep_freeTwin',
        'joinable_one_label', 'w1_q1_p1', 'w1_p1_q1', 'w1_q1_swap', 'w2_q1_p1', 'w3_p1_q1', 'w3_q1_swap',
        'ctl_q1_p1', 'w3lab', 'C3_step', 'ctl3', 'CB_hyps')
RENAMED = {'sub': 'lsub', 'E1': 'C3E1', 'E2': 'C3E2', 'triv_fwd': 'c129K_of_c120mixedK'}
DROPPED = ('mv2', 'mv2_lt', 'mv2_step', 'mv2_steps', 'mv2_applied', 'mval_ctxOf', 'mval_dctx')
PROPS = ('C120mixedK', 'C120same', 'C129K')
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
    assert re.search(r'^namespace MixedTwin$', src(), re.M)
    assert re.search(r'^end MixedTwin$', src(), re.M)


def test_imports_minimal():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.RightPath',
                                                        'CombinatorCalculusPlayground.Universality.TwinMHThetaCerts0']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_dedup_and_renames():
    c = code()
    assert len(re.findall(r'^theorem mT4_side ', src(), re.M)) == 1
    names = set(re.findall(DECL, src(), re.M))
    for n in DROPPED:
        assert n not in names, n
    for old, new in RENAMED.items():
        assert old not in names, old
        assert new in names, new
    assert not re.search(r"(?<![\w'.])(E1|E2|triv_fwd)(?![\w'])", c)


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


def test_term_defs_unique_for_stage452_scan():
    # probes/stage452_sets.py scans `^def NAME : Term := ...` across Universality/ and rejects duplicates
    mine = set(re.findall(r'^def (\w+) : Term := ', src(), re.M))
    assert mine == {'q1a', 'q1b'}
    udir = os.path.join(LIB, 'Universality')
    for f in os.listdir(udir):
        p = os.path.join(udir, f)
        if f.endswith('.lean') and p != MOD:
            assert not (mine & set(re.findall(r'^def (\w+) : Term := ', open(p).read(), re.M))), f


def test_props_only_as_hypotheses_or_iff_sides():
    s = src()
    for n in PROPS:
        assert re.search(r'^def %s : Prop :=$' % n, s, re.M), n
    allowed = {'reduce_aux': '(hsame : C120same) (h129 : C129K)', 'c120mixedK_of': '(hsame : C120same) (h129 : C129K)',
               'c120mixedK_iff': ' : C120mixedK ↔ C120same ∧ C129K ', 'c129K_of_c120mixedK': ' : C120mixedK → C129K '}
    for n in theorems():
        h = header(n)
        if re.search(r'\b(C120mixedK|C120same|C129K)\b', h):
            assert n in allowed, n
            assert allowed[n] in h, n


def test_signature_examples():
    audit = open(AUDIT).read()
    stage = audit[audit.index('-- ## Stage 592'):]
    for n in ('mT4_side', 'mixed_iff_same', 'hacc_dctx', 'mixed_freeTwin_iff_Hacc', 'mixed_freeTwin_iff_Hacc_C122',
              'c120mixed_applied', 'hacc_sub', 'c120mixedK_of', 'c120mixedK_iff', 'c129K_of_c120mixedK'):
        assert re.search(r'^\s*@MixedTwin\.%s\n|:= @MixedTwin\.%s\n' % (re.escape(n), re.escape(n)), stage, re.M), n
    assert 'example : MixedTwin.C120mixedK ↔ MixedTwin.C120same ∧ MixedTwin.C129K := @MixedTwin.c120mixedK_iff\n' in stage
    for n in PROPS + ('Labs',):
        assert re.search(r'^example : MixedTwin\.%s = ' % n, stage, re.M), n


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'MixedTwin.' + n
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
    assert not re.search(r'probes/prototypes|R117Proto|R118Proto|R117Rev|R118Rev|stage59[01]', s)
