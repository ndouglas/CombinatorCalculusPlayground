# Stage 586 tests: C121 ⟸ C122 via the rightmost INF path, in the kernel (Universality/RightPath.lean, promoted from the
# reviewed R112 prototype of Stage 585; R111 / R112). Guards: the module is imported by the root and by Audit.lean and
# imports only `Universality.JoinRhSuf`; every theorem of the module is pinned in Audit.lean with axioms within
# [propext, Quot.sound]; the headline and main lemmas have Lean-side signature `example`s; the review's name clashes are
# renamed (`Stuck`, `RSp`, `HStep`, `HSteps`, `ParI`, `IsS2`, `isS2`, `steps_S2` absent; their replacements present) and
# every declaration name is new repo-wide; C122 / C122R are `Prop` definitions (bound variable `X`) that appear in
# theorem statements only as explicit hypotheses; no sorry / native_decide / Classical / axiom / admit / #print /
# prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'RightPath.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.RightPath\n'
MAIN = ('c121_of_c122', 'c121_of_c122R', 'c122R_of_c122', 'rhSuf_of_C122', 'theoremA', 'not_sabExt_of_rpath',
        'RPath.of_join', 'rpath_iff_of_join', 'RPath.unique', 'RPath.spine', 'GChain.descend', 'gchain_of_sabExt',
        'rstuck_app_steps', 'HPath.rpath', 'headSteps_of_S2', 'rpath_iff_reduct', 'rpath_of_nf', 'pathRun_sound',
        'hpath_SSS', 'hpath_P1a', 'theoremA_P1a', 'rstuck_inhabited', 'hpath_p1', 'hpath_q1', 'c122_at_p1_q1',
        'freeTwin_witnesses')
RENAMED = {'Stuck': 'RStuck', 'RSp': 'RSpine', 'HStep': 'GHStep', 'HSteps': 'GHSteps', 'ParI': 'GParI',
           'IsS2': 'IsGS2', 'isS2': 'isGS2', 'steps_S2': 'gsteps_S2'}
DECL = r'^(?:theorem|def|abbrev|inductive|structure) (\S+)'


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
    assert re.search(r'^namespace RightPath$', src(), re.M)
    assert re.search(r'^end RightPath$', src(), re.M)


def test_imports_only_joinrhsuf():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.JoinRhSuf']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_review_clashes_renamed():
    c = code()
    for old, new in RENAMED.items():
        assert not re.search(r"(?<![\w'.])%s(?![\w'])" % re.escape(old), c), old
        assert re.search(r'\b%s\b' % re.escape(new), c), new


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


def test_c122_definitions():
    s = src()
    assert ('def C122 : Prop := ∀ τ : Term, NormalForm τ → ∀ X : GT Nat, TwinKappa.emb τ = some X → '
            '∃ n, HPath (X ⬝ xA) n\n') in s
    assert ('def C122R : Prop := ∀ τ : Term, NormalForm τ → ∀ X : GT Nat, TwinKappa.emb τ = some X → '
            '∃ n, RPath (X ⬝ xA) n\n') in s


def test_c122_only_as_explicit_hypothesis():
    for n in theorems():
        h = header(n)
        if re.search(r'\bC122R?\b', h):
            assert n in ('c121_of_c122', 'c121_of_c122R', 'c122R_of_c122', 'rhSuf_of_C122'), n
            hyp = '(h : C122R)' if n == 'c121_of_c122R' else '(h : C122)'
            assert hyp in h, n
            assert len(re.findall(r'\bC122R?\b', h)) == (2 if n == 'c122R_of_c122' else 1), n
    assert header('c121_of_c122') == '\ntheorem c121_of_c122 (h : C122) : JoinRhSuf.C121 '


def test_signature_examples():
    audit = open(AUDIT).read()
    stage586 = audit[audit.index('-- ## Stage 586'):]
    for n in ('c121_of_c122', 'c121_of_c122R', 'c122R_of_c122', 'rhSuf_of_C122', 'theoremA', 'not_sabExt_of_rpath',
              'rpath_iff_of_join', 'RPath.unique', 'HPath.rpath', 'rpath_iff_reduct', 'rpath_of_nf'):
        assert re.search(r'^example : [^@]*@RightPath\.%s\n' % re.escape(n), stage586, re.M), n
    assert 'example : RightPath.C122 → JoinRhSuf.C121 := @RightPath.c121_of_c122\n' in stage586
    assert ('example : RightPath.C122 = ∀ τ : Term, NormalForm τ → ∀ X : C45.GT Nat, TwinKappa.emb τ = some X →\n'
            '    ∃ n, RightPath.HPath (C45.GT.app X (C45.GT.c 1)) n := rfl\n') in stage586


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'RightPath.' + n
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
    assert not re.search(r'probes/prototypes|R112Proto|R112Path|stage585', s)
