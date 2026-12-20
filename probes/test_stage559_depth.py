# Stage 559 tests: the A∞-depth certificate modules (Universality/ADepth.lean, DepthTower.lean, PrefixRed.lean,
# C95Obstr.lean). Guards: the certificate table `tab` of PrefixRed.lean regenerates byte-identically from
# probes/stage559_depthcert.py (151 state-34 terms of <= 9 leaves, lengths within C96's f); every top-level theorem
# of the four files is pinned in Audit.lean with axioms within [propext, Quot.sound]; the hypothesis witnesses are
# present at the parameters where the lemmas are used (BoundBelow F96 at n = 9, 10; PRL_prefix / PRL_item
# instantiated; AinfClass's empty witness and the separate TauClass control); ONE definition of CertItem / DepthLE;
# no sorry / native_decide / Classical / axiom / admit.
import os
import re

import stage559_depthcert as G

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
FILES = {'ADepth.lean': 'ADepth', 'DepthTower.lean': 'DepthTower', 'PrefixRed.lean': 'PrefixRed',
         'C95Obstr.lean': 'C95'}


def src(f):
    return open(os.path.join(U, f)).read()


def theorems(f):
    return [m.group(1) for m in re.finditer(r'^theorem (\S+)', src(f), re.M)]


def test_table_regenerates_byte_identically():
    s, i, j = G.lean_block()
    assert s[i:j] == G.generate(9)


def test_table_shape():
    rows = re.findall(r'^  \(\(.*\), \((\.item|\.hnf)', G.generate(9), re.M)
    assert len(rows) == 151
    head = G.generate(9).split('\n')[0]
    assert '151 state-34 terms' in head and 'hnf fuel 16' in head
    assert 'allOK 16 10' in src('PrefixRed.lean')


def test_one_definition():
    allsrc = ''.join(src(f) for f in os.listdir(U) if f.endswith('.lean'))
    assert len(re.findall(r'^def CertItem\b', allsrc, re.M)) == 1
    assert len(re.findall(r'^inductive DepthLE\b', allsrc, re.M)) == 1
    for f in ('DepthTower.lean', 'PrefixRed.lean', 'C95Obstr.lean'):
        assert 'ADepth' in src(f)


def test_witnesses():
    p = src('PrefixRed.lean')
    assert re.search(r'theorem boundBelow_ten : BoundBelow F96 10 :=', p)
    assert re.search(r'theorem boundBelow_nine : BoundBelow F96 9 :=', p)
    assert 'theorem PRL_prefix_inst' in p and 'exact PRL_prefix F96 9 c96_mono boundBelow_nine h hk hn hl' in p
    assert re.search(r'PRL_item F96 10 \(c96_adm 10 \(by decide\)\) boundBelow_ten', p)
    assert re.search(r'def BoundBelow .*\n  ∀ u, KFree u →', p)
    assert re.search(r'theorem control_KSSS : ¬ BoundBelowAll F96 10 ∧ ¬ KFree vacKSSS ∧ BoundBelow F96 10', p)
    c = src('C95Obstr.lean')
    assert 'theorem AinfClass.witness : AinfClass (fun _ => False)' in c
    assert 'theorem tauClass_inhabited : TauClass TauOnly ∧ TauOnly K' in c
    t = src('DepthTower.lean')
    assert 'theorem theoremU (k : Nat) (hk : 1 ≤ k) : DepthLE (tk k) (k + 2)' in t
    assert 'theorem t1_le3 : DepthLE (tk 1) 3' in t
    assert 'theorem theoremL (k : Nat) (hk : 1 ≤ k) : ∀ d, d ≤ 1 → ¬ DepthLE (tk k) d' in t


def test_review_fixes():
    # Stage 559 review n3: PRL_item with a no-hnf item (t = e8 e8, n = 10) and PRL_prefix with a non-empty r.
    p = src('PrefixRed.lean')
    assert 'theorem PRL_item_nohnf_inst : ∃ d, d ≤ F96 10 ∧ DepthLE (app e8 e8) d' in p
    assert 'theorem PRL_prefix_nonempty_inst : ∃ d, d ≤ F96 10 ∧ DepthLE (apps e8 [S, S]) d' in p
    # n4: negative controls for the item-path checkers (a bad certificate is rejected).
    assert re.search(r'theorem control_checkC : checkC \(\.item 8 3 \(\.hnf 0\)\) e8 = true ∧ '
                     r'checkC \(\.item 8 2 \(\.hnf 0\)\) e8 = false', p)
    t = src('DepthTower.lean')
    assert re.search(r'theorem control_pathB :\n    pathB \(tk 2\) .* = false ∧', t)
    # n5: the K-free scope is stated.
    assert 'Scope: K-free terms' in src('ADepth.lean')
    # nit 3: no root-namespace names from these modules; library lemmas reused.
    for f in FILES:
        assert '_root_.' not in src(f), f
    assert 'sz_pos' not in t and 'leafCount_pos' in t
    # nit 2: no untracked prototype paths cited.
    for f in FILES:
        assert not re.search(r'probes/prototypes|DC4\.lean|leanpath\.out|prlwit\.py', src(f)), f


def test_pins():
    audit = open(os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    for f, ns in FILES.items():
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit, f
        names = theorems(f)
        assert names, f
        for t in names:
            n = t[len('_root_.'):] if t.startswith('_root_.') else '%s.%s' % (ns, t)
            m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                          r"#guard_msgs in #print axioms %s\n" % (re.escape(n), re.escape(n)), audit)
            assert m, n
            assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, n


def test_no_forbidden():
    for f in FILES:
        assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit)\b', src(f)), f
