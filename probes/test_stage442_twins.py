# Stage 442 tests: the twin probe (twinN recomputed vs Twins.lean, the <= 11-leaf census, applied-hole contexts).
# NOTE: the Lean-literal parser (_body/_parse_lean) is format-sensitive (it expects `def twinN (a : Term) : Term :=` bodies
# of `app`/atom/`twinW` tokens ending at a blank line or doc comment); if Twins.lean is reformatted it fails loudly (assert).
import os, re
import stage442_twins as T

LEAN = os.path.join(os.path.dirname(__file__), '..', 'CombinatorCalculusPlayground', 'Universality', 'Twins.lean')
Y1 = T.P('S (S (S S) S) (S S S)')
Y2 = T.P('S (S S (S S S)) (S (S S S) S)')

def _body(src, name):
    m = re.search(r'def %s \(a : Term\) : Term :=(.*?)(?=\n\s*\n|\n/--)' % name, src, re.S)
    assert m, name
    return m.group(1)

def _parse_lean(text, env):
    toks = text.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def atom():
        tok = toks[pos[0]]; pos[0] += 1
        if tok == '(':
            e = expr(); assert toks[pos[0]] == ')'; pos[0] += 1; return e
        return tok
    def expr():
        tok = toks[pos[0]]
        if tok == 'app':
            pos[0] += 1; f = atom(); x = atom(); return ('app', f, x)
        if tok == 'twinW':
            pos[0] += 1; atom(); return env['twinW']
        return atom()
    e = expr(); assert pos[0] == len(toks); return e

def lean_twinN():
    src = open(LEAN).read()
    w = _parse_lean(_body(src, 'twinW'), {})
    return _parse_lean(_body(src, 'twinN'), {'twinW': w})

def test_twinN_matches_lean():
    n = lean_twinN()
    assert T.twin_nf(Y1, 'a') == n
    assert T.twin_nf(Y2, 'a') == n

def test_census_11_is_P1():
    assert T.twin_census(11)[0] == {frozenset({Y1, Y2})}

def test_census_10_is_empty():
    assert T.twin_census(10)[0] == set()

def test_applied_holes_cases():
    h = 'hole'
    assert not T.applied_holes(h)
    assert T.applied_holes('S')
    assert T.applied_holes(('app', h, 'S'))
    assert not T.applied_holes(('app', 'S', h))
    assert T.applied_holes(('app', ('app', h, 'S'), 'S'))
    assert not T.applied_holes(('app', h, h))

CTXS = [('app', 'hole', 'S'),
        ('app', ('app', 'S', ('app', 'hole', 'S')), 'S'),
        ('app', ('app', 'S', 'S'), ('app', 'hole', 'S'))]

def test_applied_contexts_join():
    for c in CTXS:
        assert T.applied_holes(c)
        assert T.joins(T.fill(c, Y1), T.fill(c, Y2))

def test_unapplied_context_separates():
    for c in ['hole', ('app', ('app', 'S', 'S'), 'hole')]:
        assert not T.applied_holes(c)
        a, b = T.nf(T.fill(c, Y1)), T.nf(T.fill(c, Y2))
        assert a is not None and b is not None and a != b
        assert not T.joins(T.fill(c, Y1), T.fill(c, Y2))

def test_nonnormalising_applied_context_is_capped():
    # y S S is applied-hole but does not normalise within the caps (the Lean theorem still gives convertibility):
    # joins() is exact only for normalising instances; here both are capped and nothing is claimed.
    c = ('app', ('app', 'hole', 'S'), 'S')
    assert T.applied_holes(c)
    assert T.nf(T.fill(c, Y1)) is None and T.nf(T.fill(c, Y2)) is None

def test_census_reports_dropped():
    # y v that does not normalise within the caps is dropped from the census (not a twin, not separated).
    assert T.twin_census(10)[1] == 5
    assert T.twin_census(11)[1] == 24  # cumulative: 5 at 10 leaves + 19 at exactly 11

def test_sab_counts_3_to_8():
    # brute-force-verified range: the number of S a b normal forms with exactly n leaves
    assert [len(T.nfs_sab(n)) for n in range(3, 9)] == [1, 2, 5, 12, 30, 76]
