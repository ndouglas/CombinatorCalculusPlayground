# Stage 593 tests: the per-label SS restriction of the mixed-pair C120 removed in the kernel
# (Universality/MixedTwinSS.lean, promoted from the reviewed Stage 592 Task 2 prototype SSLink.lean and the reviewer's
# RevSS proofs). Guards: the module is imported by the root and by Audit.lean and imports only `Universality.MixedTwin`;
# every theorem of the module is pinned in Audit.lean with axioms within [propext, Quot.sound]; the headlines have
# Lean-side signature `example`s; `ss_split` is an iff; the duplicate `nf_appR` is gone (SpineHole.normal_appR used) and
# `sz` is renamed `tmsz`; every declaration name is new repo-wide; C120mixedAll is a `Prop` definition that appears in
# theorem statements only as an iff side; no sorry / native_decide / Classical / axiom / admit / #print / #eval / global
# notation / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'MixedTwinSS.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.MixedTwinSS\n'
MAIN = ('hacc_wrap', 'fillH_wrap', 'occursC_wrap', 'wt_wrap', 'findSS_some', 'findSS_none', 'all_aux',
        'c120mixedAll_of', 'c120mixedAll_iff', 'c120mixedAll_iff_same', 'ss_core', 'ss_lift', 'ss_split', 'peel',
        'jred_of_ss', 'jred_refl', 'lrel_rel', 'jred_reducible', 'w_ss1', 'w_ss2', 'w_jred1', 'w_peel2', 'CA_hyps')
RENAMED = {'sz': 'tmsz'}
DROPPED = ('nf_appR',)
PROPS = ('C120mixedAll',)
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
    assert re.search(r'^namespace MixedTwinSS$', src(), re.M)
    assert re.search(r'^end MixedTwinSS$', src(), re.M)


def test_imports_minimal():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.MixedTwin']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_ss_split_is_iff():
    h = header('ss_split')
    assert re.search(r'FreeTwin \(app \(app S S\) b\) \(app \(app S S\) b\'\) ↔ FreeTwin b b\'', h)


def test_dedup_and_renames():
    names = set(re.findall(DECL, src(), re.M))
    for n in DROPPED:
        assert n not in names, n
    for old, new in RENAMED.items():
        assert old not in names, old
        assert new in names, new
    assert 'SpineHole.normal_appR' in code()
    assert not re.search(r"(?<![\w'.])(nf_appR|sz)(?![\w'])", code())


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


def test_props_only_as_iff_sides():
    s = src()
    for n in PROPS:
        assert re.search(r'^def %s : Prop :=$' % n, s, re.M), n
    allowed = {'c120mixedAll_of': ' : C120mixedAll ', 'c120mixedAll_iff': ' : C120mixedAll ↔ MixedTwin.C120mixedK ',
               'c120mixedAll_iff_same': ' : C120mixedAll ↔ MixedTwin.C120same ∧ MixedTwin.C129K '}
    for n in theorems():
        h = header(n)
        if re.search(r'\bC120mixedAll\b', h):
            assert n in allowed, n
            assert allowed[n] in h, n
    # MixedTwin's open Props only as explicit hypotheses or iff sides
    for n in theorems():
        h = header(n)
        if re.search(r'\bMixedTwin\.(C120mixedK|C120same|C129K)\b', h):
            assert n in ('all_aux', 'c120mixedAll_of', 'c120mixedAll_iff', 'c120mixedAll_iff_same'), n
    assert '(h : MixedTwin.C120mixedK)' in header('all_aux')
    assert '(h : MixedTwin.C120mixedK)' in header('c120mixedAll_of')


def test_signature_examples():
    audit = open(AUDIT).read()
    stage = audit[audit.index('-- ## Stage 593'):]
    for n in ('hacc_wrap', 'ss_split', 'c120mixedAll_of', 'c120mixedAll_iff', 'c120mixedAll_iff_same', 'jred_reducible'):
        assert re.search(r':= @MixedTwinSS\.%s\n' % re.escape(n), stage), n
    assert ('example : MixedTwinSS.C120mixedAll ↔ MixedTwin.C120same ∧ MixedTwin.C129K := '
            '@MixedTwinSS.c120mixedAll_iff_same\n') in stage
    for n in PROPS + ('LabsAll',):
        assert re.search(r'^example : MixedTwinSS\.%s = ' % n, stage, re.M), n


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'MixedTwinSS.' + n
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
    assert not re.search(r'probes/prototypes|stage592', s)
    assert not re.search(r'\b(SSLink|RevSS)\.', code())
    # K-free: no K in any statement or witness (only the `Term` case splits mention `.K` / `K`)
    assert not re.search(r'\bTerm\.K\b|\bKFree\b', code())
