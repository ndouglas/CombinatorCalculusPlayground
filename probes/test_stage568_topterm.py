# Stage 568 tests: head-reduction top termination for S and HYPOTHESIS-FREE BEKW Q10 / C91 in the kernel
# (Universality/TopTermination.lean, promoted from the reviewed R95 prototype plus the reviewer's
# `rev_topTerm_of_oracle` / `rev_noInf`). Guards: the module is imported by the root and by Audit.lean and imports only
# `Universality.OracleFree`; `R95.q10_iff` has no hypotheses beyond `KFree` (source statement and a Lean-side
# `example` with the exact type in Audit.lean); the `q10_iff` / `c91` statements mention none of `HnfOracle`, `TopTerm`,
# `ArgSpiral`, `MarkovHead`; every theorem of the module is pinned in Audit.lean with axioms within
# [propext, Quot.sound]; the review nits are applied (`KFree.sub` gone, no `_root_` names); no sorry / native_decide /
# Classical / axiom / admit / #print / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'TopTermination.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.TopTermination\n'
MAIN = ('topAcc', 'q10_iff', 'q10_terms', 'q10_head_nn', 'c91', 'c91_witness', 'topTerm_of_markov',
        'topTerm_of_oracle', 'noInfRootChain', 'noInfRootChain_kfree')
HYPFREE = ('q10_iff', 'q10_terms', 'q10_head_nn', 'c91', 'c91_witness', 'topAcc', 'noInfRootChain_kfree')
FORBIDDEN_HYPS = ('HnfOracle', 'TopTerm', 'ArgSpiral', 'MarkovHead', 'h14', 'htop')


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
    assert re.search(r'^namespace R95$', src(), re.M)
    assert re.search(r'^end R95$', src(), re.M)


def test_imports_only_oraclefree():
    assert re.findall(r'^import (\S+)', src(), re.M) == ['CombinatorCalculusPlayground.Universality.OracleFree']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_q10_iff_has_no_hypotheses():
    assert header('q10_iff') == '\ntheorem q10_iff : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) '
    audit = open(AUDIT).read()
    assert 'example : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) := R95.q10_iff\n' in audit
    assert ('example : ∀ {R : Term → Term → Prop}, C91.HnfBisim R → ∀ {t u : Term}, R t u →\n'
            '    HnfAut.st t = HnfAut.st u := @R95.c91\n') in audit
    assert 'example : ∀ {G b : Term}, KFree (Term.app G b) → R95.TopAcc G b := @R95.topAcc\n' in audit
    assert 'example : HnfOracle → TopTerm := R95.topTerm_of_oracle\n' in audit


def test_hypothesis_free_statements():
    for n in HYPFREE:
        h = header(n)
        for w in FORBIDDEN_HYPS:
            assert not re.search(r'\b%s\b' % w, h), (n, w)
    assert header('c91') == ('\ntheorem c91 {R : Term → Term → Prop} (hR : C91.HnfBisim R) {t u : Term} (h : R t u) :\n'
                             '    HnfAut.st t = HnfAut.st u ')
    assert header('topAcc') == '\ntheorem topAcc {G b : Term} (hk : KFree (app G b)) : TopAcc G b '
    assert 'c91 C91.HnfBisim.witness C91.witness_ctl.1' in src()


def test_oracle_route():
    assert header('topTerm_of_oracle') == '\ntheorem topTerm_of_oracle (O : HnfOracle) : TopTerm '
    assert header('topTerm_of_markov') == '\ntheorem topTerm_of_markov (hm : MarkovHead) : TopTerm '
    assert 'def MarkovHead : Prop := ∀ t, KFree t → ¬¬ R94.HasHnf t → R94.HasHnf t' in src()


def test_local_definitions():
    defs = re.findall(r'^(?:def|abbrev|inductive|structure) (\S+)', src(), re.M)
    assert defs == ['TopAcc', 'isP', 'InQ', 'QQQ', 'QQ', 'Inv', 'InQ2', 'TopTermNN', 'MarkovHead', 'qd', 'qst',
                    'chkM2', 'chkS0', 'chkUp', 'chkModel']
    assert ('inductive TopAcc : Term → Term → Prop\n'
            '  | intro (G b : Term) : (∀ p q, HeadSteps G (app (app S p) q) → TopAcc (app p b) (app q b)) → '
            'TopAcc G b\n') in src()


def test_review_nits_applied():
    s = src()
    assert '_root_' not in s
    assert 'KFree.sub' not in s
    assert 'whole regular certificate' not in s
    assert 'Side result' in s


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'R95.' + n
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(full), re.escape(full)), audit)
        assert m, full
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, full


def test_no_forbidden():
    s = src()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert not re.search(r'\b(by_contra|Decidable\.em|macro|notation|instance|variable|section)\b', code())
    assert not re.search(r'^(attribute|set_option (?!autoImplicit false))', s, re.M)
    assert '#print' not in s
    assert '#check' not in s
    assert not re.search(r'probes/prototypes|r95rev|TT2|rev_', code())
