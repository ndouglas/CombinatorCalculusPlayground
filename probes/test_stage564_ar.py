# Stage 564 tests: the arity-collapse (AR) chain in the library (Universality/AR*.lean, promoted from the reviewed
# R88-R91 prototypes, Stages 560-563) and its assembly (ARConserv.lean, ARCollapse.lean). Guards: ONE definition of
# the shared notions (atom count, Term -> GT bridge, closed terms; the twin notions are TwinKappa.Free's R56
# transcriptions); `Conservation` is the term-wise WN => SN statement over C45.GT Nat; AR / AR0 / C100 are assembled
# as single theorems from it (and outright from the proof of conservation); every hypothesis structure has a witness
# at its use site; every top-level theorem is pinned in Audit.lean with axioms within [propext, Quot.sound]; no sorry /
# native_decide / Classical / axiom / admit; `def X : Term` names unique repo-wide; no prototype paths cited.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
FILES = {'ARBase.lean': 'ARBase', 'AREta.lean': 'R88Eta', 'ARPeelA.lean': 'R88PeelA', 'ARProp3.lean': 'R88P3',
         'ARArity.lean': 'R91AE', 'ARSt.lean': 'R88ST', 'ARBisim.lean': 'R88AR', 'ARCell1.lean': 'R89C1',
         'AREta2.lean': 'R89E2', 'ARThm2.lean': 'R90T2', 'ARPropT.lean': 'R90PT', 'ARC101.lean': 'R91C',
         'ARProp1.lean': 'R91P1', 'ARCellSxy.lean': 'ARCell', 'ARConserv.lean': 'ARConserv',
         'ARCollapse.lean': 'ARCollapse'}


def src(f):
    return open(os.path.join(U, f)).read()


def theorems(f):
    # every theorem declaration, whatever its modifiers (private / protected / noncomputable / @[attr]), so that a
    # modified declaration cannot escape the pin guard (Stage 564 review nit 3)
    return [m.group(1) for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
                                            r'theorem (\S+)', src(f), re.M)]


def test_modules_imported():
    root = open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    for f, ns in FILES.items():
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in root, f
        assert re.search(r'^namespace %s$' % ns, src(f), re.M), f


def test_one_definition():
    allsrc = ''.join(src(f) for f in FILES)
    for name in ('cnt', 'toGT', 'Cl', 'sz', 'apps', 'EtaHnf', 'Twin1', 'ARRel', 'Conservation', 'SN', 'WN',
                 'NfTwinAt', 'PeelShape', 'C100'):
        n = len(re.findall(r'^(def|inductive|abbrev) %s\b' % re.escape(name), allsrc, re.M))
        assert n == 1, (name, n)
    for gone in ('toGT91', 'AF', 'Pure'):
        assert not re.search(r'^def %s\b' % gone, allsrc, re.M), gone
    # the R56 notions are the library's, not redefined
    for name in ('R56Twin', 'R56Rel', 'R56Reducible', 'TwinAt', 'Join', 'Normal'):
        assert not re.search(r'^(def|inductive) %s\b' % name, allsrc, re.M), name


def test_term_def_names_unique_repo_wide():
    names = {}
    for dp, _, fs in os.walk(os.path.join(ROOT, 'CombinatorCalculusPlayground')):
        for f in fs:
            if f.endswith('.lean'):
                for m in re.finditer(r'^def (\S+) : Term :=', open(os.path.join(dp, f)).read(), re.M):
                    names.setdefault(m.group(1), []).append(f)
    for f in FILES:
        for m in re.finditer(r'^def (\S+) : Term :=', src(f), re.M):
            assert len(names[m.group(1)]) == 1, (m.group(1), names[m.group(1)])


def test_conservation_statement():
    c = src('ARConserv.lean')
    assert re.search(r'^def SN \(t : GT Nat\) : Prop := Acc \(fun u v => GT\.Step v u\) t$', c, re.M)
    assert re.search(r'^def WN \(t : GT Nat\) : Prop := ∃ n, Normal n ∧ GT\.Steps t n$', c, re.M)
    assert re.search(r'^def Conservation : Prop := ∀ t : GT Nat, WN t → SN t$', c, re.M)
    assert 'Terese' in c and 'O\'Donnell' in c and 'Klop' in c and 'Church' in c


def test_assembly_statements():
    a = src('ARCollapse.lean')
    assert re.search(r'^theorem ar0_of_conservation \(hC : Conservation\) : R91P1\.AR0', a, re.M)
    assert re.search(r'^theorem ar_of_conservation \(hC : Conservation\) : ARnn', a, re.M)
    assert re.search(r'^theorem c100_of_conservation \(hC : Conservation\) : C100', a, re.M)
    assert re.search(r'^def ARnn : Prop := ∀ x y : GT Nat, Cl x → Cl y → R56Twin x y → ¬¬ R91P1\.ARRel x y$', a, re.M)
    assert re.search(r'^theorem ar_of_dec \(h0 : R91P1\.AR0\)', a, re.M)
    # conservation proved, and AR / AR0 / C100 outright
    assert re.search(r'^theorem conservation : Conservation := by$', src('ARConserv.lean'), re.M)
    assert re.search(r'^theorem ar0 : R91P1\.AR0 := ar0_of_conservation conservation$', a, re.M)
    assert re.search(r'^theorem c100 : C100 := c100_of_conservation conservation$', a, re.M)
    assert re.search(r'^theorem ar : ARnn := ar_of_conservation conservation$', a, re.M)
    assert re.search(r'^theorem ar_of_em \(hd : ∀ x y : GT Nat, R56Reducible x y ∨ ¬ R56Reducible x y\) : R91P1\.AR', a, re.M)
    assert re.search(r'^def C100 : Prop := ∀ x y : GT Nat, Cl x → Cl y → Normal x → Normal y → x ≠ y →\n'
                     r'  NfTwinAt 2 x y → ¬ NfTwinAt 1 x y → PeelShape x y$', a, re.M)
    # R91 Prop 1's AR / AR0 are R56's notions verbatim (TwinKappa.Free)
    p = src('ARProp1.lean')
    assert 'def AR : Prop := ∀ x y, Cl x → Cl y → R56Twin x y → ARRel x y' in p
    assert 'def AR0 : Prop := ∀ x y, Cl x → Cl y → R56Twin x y → ¬ R56Reducible x y → Twin1 x y' in p


def test_witnesses():
    assert 'theorem cellSxy_hyps' in src('ARCellSxy.lean')
    a = src('ARCollapse.lean')
    for w in ('theorem ofGT_link_inst', 'theorem dispatch_inst', 'theorem peel_inst', 'theorem c100_inst',
              'theorem link {x : GT Nat} (hc : Cl x) (hn : Normal x) : ∃ τ, KFree τ ∧ (toGT τ : GT Nat) = x ∧ NormalForm τ'):
        assert w in a, w
    c = src('ARConserv.lean')
    for w in ('theorem sn_S : SN (S : GT Nat)', 'theorem not_SN_ez : ¬ SN (toGT ezWitness : GT Nat)',
              'theorem not_WN_ez : ¬ WN (toGT ezWitness : GT Nat)'):
        assert w in c, w
    assert 'theorem dispatch_inst' in a and 'theorem ar0_inst' in a and 'theorem ar_inst' in a
    assert 'ar0 _ _ cl_k₁ cl_k₂ r56Twin_kappa TwinKappa.Free.kappa_irreducible.not_R56Reducible' in a


def test_pins():
    audit = open(os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    for f, ns in FILES.items():
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit, f
        names = theorems(f)
        assert names, f
        for t in names:
            n = '%s.%s' % (ns, t)
            m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                          r"#guard_msgs in #print axioms %s\n" % (re.escape(n), re.escape(n)), audit)
            assert m, n
            assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, n


def test_pin_guard_sees_modifiers():
    # the guard's pattern catches modified theorems (a private / protected theorem would otherwise go unpinned)
    for f in FILES:
        assert not re.search(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private|protected)\s', src(f), re.M), f
        bare = len(re.findall(r'^theorem ', src(f), re.M))
        assert len(theorems(f)) == bare, f
    probe = 'theorem a : True := trivial\nprivate theorem b : True := trivial\nprotected theorem c : True := trivial\n'
    got = [m.group(1) for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
                                           r'theorem (\S+)', probe, re.M)]
    assert got == ['a', 'b', 'c'], got


def test_branch_coverage_witnesses():
    a = src('ARCollapse.lean')
    for w in ('theorem ar0_inst2', 'theorem dispatch_inst_sxy', 'theorem sxy_path_inst', 'theorem cellSxy_joint',
              'theorem sxy_reducible'):
        assert w in a, w
    assert 'ARCell.cellSxy ⟨trivial, trivial⟩ cl_k₁ ⟨trivial, trivial⟩ cl_k₂' in a


def test_no_undecidability_claim():
    # R56-reducibility is not known to be decidable; no doc may call it undecidable (Stage 564 review n1)
    for f in FILES:
        s = src(f)
        assert not re.search(r'not decidable|undecidable', s), f


def test_no_forbidden():
    for f in FILES:
        s = src(f)
        assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit)\b', s), f
        assert '#print' not in s, f
        assert '_root_.' not in s, f
        assert not re.search(r'probes/prototypes|r91rev|lean/[A-Z]\w*\.lean', s), f
