# Stage 598 tests: R33 conflict paths in the kernel (Universality/ConflictPath.lean), (S1) of route T. Guards: the
# module is imported by the root and by Audit.lean and imports only the modules holding the four schema lemmas
# (Certificates, HnfAut, HnfSep); `CPath` has exactly one constructor per schema lemma, each proof case discharged by
# that lemma; `not_joinable` / `not_conv` / `check_sound` have the R33 form and Lean-side signature `example`s; every
# theorem is pinned in Audit.lean with axioms within [propext, Quot.sound]; the instances cover st / arity / B / A and
# are closed by `decide`; every declaration name is new repo-wide; no sorry / native_decide / Classical / axiom / admit
# / #print / #eval / K.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'ConflictPath.lean')
AUDIT = os.path.join(LIB, 'Audit.lean')
IMPORT = 'import CombinatorCalculusPlayground.Universality.ConflictPath\n'
MAIN = ('not_joinable', 'not_conv', 'hnfArgs_sound', 'apps_append_single', 'splitOuter_sound', 'hnfPair_sound',
        'outerPair_sound', 'check_sound', 'check_not_joinable', 'cp_inst_st', 'cp_inst_arity', 'cp_inst_hnfArg',
        'cp_inst_outer', 'cp_inst_hnfArg_path')
DECL = r'^(?:theorem|def|abbrev|inductive|structure) (\S+)'


def src():
    return open(MOD).read()


def code():
    return re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', src(), flags=re.S))


def theorems():
    return re.findall(r'^theorem (\S+)', src(), re.M)


def header(name):
    s = src()
    i = s.index("\ntheorem %s " % name)
    return re.split(r":=|\n  \|", s[i:], maxsplit=1)[0]


def test_module_imported():
    assert IMPORT in open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    assert IMPORT in open(AUDIT).read()
    assert re.search(r'^namespace ConflictPath$', src(), re.M)
    assert re.search(r'^end ConflictPath$', src(), re.M)


def test_imports_minimal():
    assert re.findall(r'^import (\S+)', src(), re.M) == [
        'CombinatorCalculusPlayground.Universality.Certificates',
        'CombinatorCalculusPlayground.Universality.HnfAut',
        'CombinatorCalculusPlayground.Universality.HnfSep']


def test_main_theorems_present():
    ts = theorems()
    for n in MAIN:
        assert n in ts, n
    assert len(ts) == len(set(ts))


def test_cpath_constructors_mirror_schema_lemmas():
    s = code()
    body = s[s.index('inductive CPath'):s.index('theorem not_joinable')]
    assert re.findall(r'^  \| (\w+)', body, re.M) == ['stNe', 'arity', 'hnfArg', 'outer']
    proof = s[s.index('theorem not_joinable '):s.index('theorem not_conv')]
    for ctor, lemma in (('stNe', 'not_joinable_of_st_ne'), ('arity', 'not_joinable_hnf_arity'),
                        ('hnfArg', 'HnfSep.not_joinable_hnf_args'), ('outer', 'HnfSep.not_joinable_of_outer_st34')):
        arm = re.search(r'\| %s .*?(?=\n  \||\Z)' % ctor, proof, re.S)
        assert arm and lemma in arm.group(0), ctor
    # B: same-arity S-hnfs (≤ 2) and a path between the j-th arguments; A: state-34 prefixes, i-th outer items
    assert '(hlen : as.length = bs.length)' in body and '(p : CPath c e)' in body
    assert '(hH : st H = 34) (hH\' : st H\' = 34)' in body and '(p : CPath a b)' in body
    assert 'xs.reverse[i]? = some a' in body


def test_headline_forms():
    assert '(h : CPath t u) : ¬ Joinable t u' in header('not_joinable')
    assert '(h : CPath t u) : ¬ RS.SK.Conv t u' in header('not_conv')
    assert 'checkPath c t u = true → CPath t u' in header('check_sound')


def test_instances_by_decide():
    s = src()
    for n, c in (('cp_inst_st', '.st'), ('cp_inst_arity', '.arity 0 1'), ('cp_inst_hnfArg', '.hnfArg 1 2 1 .st'),
                 ('cp_inst_outer', '.outer 0 0 0 .st')):
        i = s.index('\ntheorem %s ' % n)
        body = s[i:s.index('\n\n', i)]
        assert '¬ Joinable' in body and '(c := %s) (by decide)' % c in body, n


def test_converse_not_claimed():
    s = src()
    assert '**Not claimed: the converse**' in s
    assert 'EQUAL signatures' in s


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
    assert not re.findall(r'^def (\w+) : Term := ', src(), re.M)


def test_signature_examples():
    audit = open(AUDIT).read()
    stage = audit[audit.index('-- ## Stage 598'):]
    for n in ('not_joinable', 'not_conv', 'check_sound', 'check_not_joinable'):
        assert re.search(r':=\s+@ConflictPath\.%s\n' % re.escape(n), stage), n


def test_pins():
    audit = open(AUDIT).read()
    for n in theorems():
        full = 'ConflictPath.' + n
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(full), re.escape(full)), audit)
        assert m, full
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, full


def test_no_forbidden():
    s = src()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert not re.search(r'\b(by_contra|Decidable\.em|macro|instance)\b', code())
    assert not re.search(r'^(?!local )\S*\s*(notation|infixl?|infixr|prefix|postfix)\b', code(), re.M)
    assert not re.search(r'^(attribute|set_option)', s, re.M)
    assert 'decide +kernel' not in s
    for kw in ('#print', '#check', '#eval'):
        assert kw not in s
    assert not re.search(r'probes/prototypes', s)
    assert not re.search(r'\bTerm\.K\b|\.K\b', code())
