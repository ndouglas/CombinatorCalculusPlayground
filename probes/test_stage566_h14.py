# Stage 566 tests: `h14` (no K-free argument spiral, BEKW Theorem 14 left-spine case) in the kernel
# (Universality/NoArgSpiral.lean, promoted from the reviewed R93 prototype). Guards: `R93Spiral.h14` has exactly the
# hypothesis type the library consumes and no hypotheses of its own; `ArgSpiral` is the library's (not redefined);
# the non-vacuity control `spiralK` (a K-term argument spiral) is present; every theorem of the module is pinned in
# Audit.lean with axioms within [propext, Quot.sound]; the `_nh` corollaries are the library theorems that take an
# `h14`-shaped hypothesis or mention `ArgSpiral` (a textual grep, a coarse cross-check only); the authoritative,
# kernel-level completeness and exactness check is the Lean guard Universality/NoArgSpiralGuard.lean (review n2),
# elaborated by `lake build` via Main.lean in an environment that this test checks contains every library module; the
# originals keep their `h14` argument (existing pins stay valid); no sorry / native_decide / Classical / axiom / admit /
# #print / prototype paths.
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, 'CombinatorCalculusPlayground')
MOD = os.path.join(LIB, 'Universality', 'NoArgSpiral.lean')
GUARD = os.path.join(LIB, 'Universality', 'NoArgSpiralGuard.lean')
CONSUMERS = {'IsStream.items_unbounded', 'IsStream.recurrence_needs_divergent_item',
             'IsStream.not_literally_periodic', 'items_unbounded_of_noHnf', 'Q10.st_eng_eq_34', 'Q10.q10_terms',
             'Q10.q10_head', 'Q10.q10_iff', 'C91.c91'}
H14 = '∀ t, KFree t → ¬ ArgSpiral t'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*theorem (\S+)')


def lean_files():
    for dp, _, fs in os.walk(LIB):
        for f in fs:
            if f.endswith('.lean'):
                yield os.path.join(dp, f)


def decls(path):
    """(fully qualified name, header up to ':=') of every theorem, tracking `namespace` / `section` / `end`."""
    lines = open(path).read().split('\n')
    stack, out = [], []
    for i, line in enumerate(lines):
        m = re.match(r'^(namespace|section)\s*(\S*)', line)
        if m:
            stack.append((m.group(1), m.group(2)))
            continue
        if re.match(r'^end\b', line) and stack:
            stack.pop()
            continue
        m = DECL.match(line)
        if m:
            ns = '.'.join(n for k, n in stack if k == 'namespace' and n)
            name = m.group(1)
            if name.startswith('_root_.'):
                name = name[len('_root_.'):]
            elif ns:
                name = ns + '.' + name
            header = '\n'.join(lines[i:i + 12])
            header = header.split(':=')[0]
            out.append((name, header))
    return out


def h14_consumers():
    """Library theorems taking an explicit `h14`-shaped hypothesis (any binder name)."""
    pat = re.compile(r'\(\w+ : ' + re.escape(H14) + r'\)')
    found = set()
    for p in lean_files():
        if p in (MOD, GUARD):
            continue
        for name, header in decls(p):
            if pat.search(header):
                found.add(name)
    return found


def argspiral_mentions():
    """Library theorems (outside this module and the guard) whose header mentions `ArgSpiral` at all (review n2)."""
    found = set()
    for p in lean_files():
        if p in (MOD, GUARD):
            continue
        for name, header in decls(p):
            if re.search(r'\bArgSpiral\b', header):
                found.add(name)
    return found


def test_module_imported():
    root = open(os.path.join(ROOT, 'CombinatorCalculusPlayground.lean')).read()
    audit = open(os.path.join(LIB, 'Audit.lean')).read()
    assert 'import CombinatorCalculusPlayground.Universality.NoArgSpiral\n' in root
    assert 'import CombinatorCalculusPlayground.Universality.NoArgSpiral\n' in audit
    assert re.search(r'^namespace R93Spiral$', open(MOD).read(), re.M)


def test_h14_statement():
    s = open(MOD).read()
    assert re.search(r'^theorem h14 : ' + re.escape(H14) + r' := by$', s, re.M)
    # ArgSpiral is the library's (ItemGrowth.lean), defined once repo-wide
    defs = [p for p in lean_files() if re.search(r'^def ArgSpiral\b', open(p).read(), re.M)]
    assert [os.path.basename(p) for p in defs] == ['ItemGrowth.lean']
    assert 'def ArgSpiral (t : Term) : Prop := ∃ a as, t ⟶* apps t (a :: as)' in open(defs[0]).read()
    for name in ('Step', 'Steps', 'KFree', 'apps', 'leafCount', 'ArgSpiral', 'Term'):
        assert not re.search(r'^(def|inductive|abbrev) %s\b' % name, s, re.M), name


def test_nonvacuity_control():
    s = open(MOD).read()
    assert 'def spiralKW : Term := app2 S (app2 S I I) (app K S)' in s
    assert 'theorem spiralK : ArgSpiral (app spiralKW spiralKW)' in s
    assert 'theorem spiralK_notKFree : ¬ KFree (app spiralKW spiralKW)' in s


def test_term_def_names_unique_repo_wide():
    names = {}
    for p in lean_files():
        for m in re.finditer(r'^def (\S+) : Term :=', open(p).read(), re.M):
            names.setdefault(m.group(1), []).append(p)
    for m in re.finditer(r'^def (\S+) : Term :=', open(MOD).read(), re.M):
        assert len(names[m.group(1)]) == 1, (m.group(1), names[m.group(1)])


def test_nh_corollaries_match_consumers():
    consumers = h14_consumers()
    expected = CONSUMERS
    assert consumers == expected, consumers ^ expected
    wide = argspiral_mentions()
    assert wide == expected | {'IsStream.argSpiral_of_eq'}, wide ^ (expected | {'IsStream.argSpiral_of_eq'})
    mod = dict(decls(MOD))
    nh = {n[:-3] for n in mod if n.endswith('_nh')}
    assert nh == consumers, nh ^ consumers
    src = open(MOD).read()
    for c in consumers:
        header = mod[c + '_nh']
        assert 'ArgSpiral' not in header, c
        body = src.split('theorem %s_nh ' % c, 1)[1].split('\n\n')[0]
        assert 'R93Spiral.h14' in body, c


def test_pins():
    audit = open(os.path.join(LIB, 'Audit.lean')).read()
    names = [n for n, _ in decls(MOD)]
    assert len(names) == 35
    for n in names + ['IsStream.items_unbounded', 'Q10.q10_iff', 'C91.c91', 'items_unbounded_of_noHnf']:
        m = re.search(r"/-- info: '%s' (does not depend on any axioms|depends on axioms: \[([^\]]*)\]) -/\n"
                      r"#guard_msgs in #print axioms %s\n" % (re.escape(n), re.escape(n)), audit)
        assert m, n
        assert set((m.group(2) or '').replace(' ', '').split(',')) - {''} <= {'propext', 'Quot.sound'}, n


def test_no_forbidden():
    s = open(MOD).read()
    assert not re.search(r'\b(sorry|native_decide|Classical|axiom|admit|opaque|partial|unsafe|implemented_by)\b', s)
    assert '#print' not in s
    assert '_root_.' not in s
    assert not re.search(r'probes/prototypes/stage566/review|r93rev|lean/[A-Z]\w*\.lean', s)


def lib_closure():
    """Library modules reachable from the root `CombinatorCalculusPlayground` by imports."""
    seen, todo = set(), ['CombinatorCalculusPlayground']
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        src = open(os.path.join(ROOT, *m.split('.')) + '.lean').read()
        todo += [i for i in re.findall(r'^import (\S+)', src, re.M) if i.startswith('CombinatorCalculusPlayground')]
    return seen


def test_lean_guard():
    """Review n2: the kernel-level guard is elaborated by `lake build` in the whole-library environment."""
    g = open(GUARD).read()
    assert g.startswith('import Lean\nimport CombinatorCalculusPlayground\n')
    assert 'import CombinatorCalculusPlayground.Universality.NoArgSpiralGuard\n' in open(os.path.join(ROOT, 'Main.lean')).read()
    assert re.search(r'^defaultTargets = \["ccp"\]$', open(os.path.join(ROOT, 'lakefile.toml')).read(), re.M)
    mods = {os.path.relpath(p, ROOT)[:-5].replace(os.sep, '.') for p in lean_files()}
    closure = lib_closure()
    assert 'CombinatorCalculusPlayground.Universality.NoArgSpiralGuard' not in closure
    assert mods - closure == {'CombinatorCalculusPlayground.Universality.NoArgSpiralGuard'}, mods - closure
    pairs = set(re.findall(r'\(``(\S+), ``(\S+)_nh\)', g))
    assert pairs == {(c, c) for c in CONSUMERS}, pairs
    assert '/-- info: exact: 9 _nh corollaries -/\n#guard_msgs in #eval NoArgSpiralGuard.checkExact\n' in g
    assert ('/-- info: complete: 12 ArgSpiral-mentioning constants, 9 h14 consumers -/\n'
            '#guard_msgs in #eval NoArgSpiralGuard.checkComplete\n') in g
    assert 't.equal tn' in g
    assert not re.search(r'\b(sorry|native_decide|axiom|admit|implemented_by)\b', g)
