# Stage 550 (review B1) tests: the hnf oracle hypothesis is satisfiable, and the pre-fix one was not.
# * Descent.lean's `HnfOracle` specification is over K-free terms (some_spec / none_spec take `KFree t`);
# * the pre-fix specification survives only as the regression control `HnfOracleAll`, with `HnfOracleAll.empty`
#   (uninhabitable, axioms [propext]) pinned in Audit.lean;
# * the meta-level consistency witness probes/lean_checks/OracleNonempty.lean (outside the library, not imported by
#   the root file or Audit.lean) compiles with `lake env lean`, and `oracle_nonempty` depends on exactly
#   [propext, Classical.choice, Quot.sound] — Classical is expected there and only there.
import os
import re
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
CHECK = os.path.join(ROOT, 'probes', 'lean_checks', 'OracleNonempty.lean')


def test_oracle_spec_is_kfree():
    d = open(os.path.join(LIB, 'Universality', 'Descent.lean')).read()
    m = re.search(r'structure HnfOracle where\n(.*?)\n\n', d, re.S)
    body = m.group(1)
    assert 'some_spec : ∀ {t h : Term}, KFree t → hnf t = some h →' in body
    assert 'none_spec : ∀ {t : Term}, KFree t → hnf t = none → NoHnf t' in body


def test_regression_control_pinned():
    d = open(os.path.join(LIB, 'Universality', 'Descent.lean')).read()
    assert 'structure HnfOracleAll where' in d
    assert 'theorem HnfOracleAll.empty (O : HnfOracleAll) : False' in d
    uses = [l for l in open(os.path.join(LIB, 'Universality', 'Q10.lean')) if 'HnfOracleAll ' in l and 'theorem' in l]
    assert uses == []
    audit = open(os.path.join(LIB, 'Audit.lean')).read()
    assert "/-- info: 'HnfOracleAll.empty' depends on axioms: [propext] -/\n" \
           "#guard_msgs in #print axioms HnfOracleAll.empty\n" in audit


def test_witness_outside_library():
    root = open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    audit = open(os.path.join(LIB, 'Audit.lean')).read()
    for text in (root, audit):
        # Stage 567's oracle-FREE module (Universality.OracleFree) is allowed; any other Oracle import is not
        assert not [l for l in text.splitlines() if l.startswith('import') and 'Oracle' in l
                    and l.strip() != 'import CombinatorCalculusPlayground.Universality.OracleFree']
        assert 'OracleCheck' not in text   # no pin of the witness
    # no library pin of the oracle-relative theorems shows Classical.choice
    for name in ('exists_stream', 'items_unbounded_of_noHnf', 'item_periodic_of_noHnf', 'Q10.q10_iff',
                 'Q10.q10_head', 'Q10.q10_terms', 'HnfOracleAll.empty'):
        m = re.search(r"/-- info: '%s' depends on axioms: \[([^\]]*)\] -/" % re.escape(name), audit)
        assert m and set(m.group(1).split(', ')) <= {'propext', 'Quot.sound'}, name


def test_oracle_nonempty_compiles_with_classical():
    r = subprocess.run(['lake', 'env', 'lean', CHECK], cwd=ROOT, capture_output=True, text=True, timeout=600)
    out = r.stdout + r.stderr
    assert r.returncode == 0, out
    assert out.strip() == "'OracleCheck.oracle_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]", out
    text = open(CHECK).read()
    assert 'META-LEVEL CONSISTENCY CHECK, not a project theorem' in text
    assert 'sorry' not in text and 'native_decide' not in text
