# probes/test_stage441_unfold.py -- Stage 441: the twin of checkCertE (atom-kind table, engine and W unfolding;
# Universality/Certificates.lean), its search, the closedE route of the template chain and its renderers
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage435_wbase as W
import stage437_templates as T
import stage441_unfold as U

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0; H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches(); yield; T.reset_caches()

# the 15 non-ok rows of probes/stage440_rerun183.jsonl, i437 order (71-74, 80-83, 107, 108, 140, 161, 293, 341, 432)
Y15 = ['S S (S S) (S S (S S S (S S))) S', 'S S (S S) (S S (S (S S) S S)) S', 'S S (S S) (S S (S (S S) S) S) S',
       'S S (S S) (S S (S (S S)) S S) S', 'S S S S (S S (S S S (S S))) S', 'S S S S (S S (S (S S) S S)) S',
       'S S S S (S S (S (S S) S) S) S', 'S S S S (S S (S (S S)) S S) S', 'S (S S S) (S S (S (S S) S)) S S',
       'S (S S S) (S S (S (S S)) S) S S', 'S S (S S S (S (S (S (S S)))) S)', 'S S (S S S (S (S (S (S S))))) S',
       'S S (S S (S (S S)) (S S S) (S S))', 'S S (S S S (S S (S (S (S S)))) S)',
       'S S (S S S (S S (S (S (S S))))) S']
# the sample: one y per separating path of the spike (e5_deriv.out: q = 2 D.pos4 i437 140, D.pos2 i437 341;
# the q = 3 class i437 71) plus one more q = 3 of each other shape (i437 80, 107); i437 293 (q = 2 D.pos5) is in
# Step 4's re-run only (its earlier routes spend the 60 s budget on template witnesses)
SAMPLE = [Y15[10], Y15[13], Y15[0], Y15[4], Y15[8]]

Y5095 = Y15[10]                                  # Certificates.lean's u5095 (i 5095 of the (E5) census)
U5095_SYM = ("(.app (.app .S .S) (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S (.app .S (.app .S .S))))) "
             ".S))")
U5095_CERT = ('peel', 1, ('unfoldEL', ('unfoldEL', ('peel', 0, ('hnfVsDiv',)))))

def _u5095():
    _, lsym = C.sym_round(Y5095)
    return C.sym_parse(Y5095), lsym

def test_u5095_is_the_lean_round():
    ysym, lsym = _u5095()
    assert C.lean_sterm(ysym) == U5095_SYM
    assert C.lean_list(lsym, C.lean_sterm) == (
        "[(.var 1), (.app (.app (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S (.app .S (.app .S .S))))) .S) "
        "(.var 0)) (.var 1))]")

def test_check_cert_e_matches_lean_examples():
    # Certificates.lean's decide examples (the Stage 441 smoke-test section), verdict by verdict
    ysym, lsym = _u5095()
    L, R = W.wbase_left(ysym), W.wbase_right1(ysym)
    ck = lambda tab, fuel, x, xp, c: U.check_cert_e([], 2, ysym, lsym, tab, fuel, x, xp, c)
    ENG, W0F, W0T = ('eng',), ('w', 0, False), ('w', 0, True)
    assert ck(U.TAB0, U.FUEL_E, L, R, U5095_CERT) is True
    assert ck(U.TAB0, 3, L, R, U5095_CERT) is False
    assert ck(U.TAB0, U.FUEL_E, L, R, ('peel', 1, ('unfoldEL', ('peel', 0, ('hnfVsDiv',))))) is False
    assert ck(U.TAB0, U.FUEL_E, L, R, ('peel', 1, ('unfoldEL', ('unfoldEL', ('peel', 0, ('arity',)))))) is False
    assert ck([ENG, W0F], 1, 'v1', 'S', ('unfoldL', [('hnfVsDiv',), ('hnfVsDiv',)])) is True
    assert ck([ENG, W0F], 1, 'v1', 'S', ('unfoldL', [('hnfVsDiv',)])) is False
    assert ck([ENG, W0T], 1, 'v1', 'S', ('unfoldL', [('hnfVsDiv',)])) is True
    assert ck([ENG, W0T], 1, 'S', 'v1', ('unfoldER', ('hnfVsDiv',))) is False
    assert ck([ENG, W0T], 1, 'S', 'v0', ('unfoldR', [('hnfVsDiv',)])) is False
    assert ck([ENG, W0T], 1, 'S', 'v0', ('unfoldER', ('hnfVsDiv',))) is True
    assert T.check_cert([], 2, ysym, lsym, U.FUEL_E, L, R, U5095_CERT) is False
    assert T.check_cert([], 2, ysym, lsym, 1, 'S', 'v0', ('unfoldER', ('hnfVsDiv',))) is False

def test_alternatives_and_fresh_atoms():
    # report §8: zero tower first and only when pos = false; .w e false always appended; e read from the table;
    # engAlt appends .eng and .w L true; the round renamed 0 -> L, 1 -> L + 1
    ysym, lsym = _u5095()
    tab = [('eng',), ('eng',), ('eng',), ('w', 2, False)]
    e, alts, tab1 = U.w_alts_e(ysym, lsym, tab, 3)
    assert e == 2 and len(alts) == 2 and tab1 == tab + [('w', 2, False)]
    assert alts[1] == [C.rename(t, {'v0': 'v2', 'v1': 'v4'}) for t in lsym]
    e, alts, tab1 = U.w_alts_e(ysym, lsym, [('eng',), ('w', 0, True)], 1)
    assert (e, len(alts), tab1) == (0, 1, [('eng',), ('w', 0, True), ('w', 0, False)])
    assert U.w_alts_e(ysym, lsym, tab, 0) is None and U.w_alts_e(ysym, lsym, tab, 9) is None
    rnd, tab2 = U.eng_alt(lsym, tab, 2)
    assert rnd == [C.rename(t, {'v0': 'v4', 'v1': 'v5'}) for t in lsym]
    assert tab2 == tab + [('eng',), ('w', 4, True)]
    assert U.eng_alt(lsym, tab, 3) is None and U.eng_alt(lsym, tab, 7) is None

def test_eng_shift_reads_the_table():
    ysym, lsym = _u5095()
    x, xp = C.sym_app('v0', 'S'), C.sym_app('v2', 'S', 'S')
    assert U.check_cert_e([1], 2, ysym, lsym, [('eng',), ('eng',), ('eng',)], 0, x, xp, ('engShift',)) is True
    assert U.check_cert_e([1], 2, ysym, lsym, [('eng',), ('eng',), ('w', 0, True)], 0, x, xp, ('engShift',)) is False
    assert U.check_cert_e([1], 2, ysym, lsym, [('eng',), ('eng',)], 0, x, xp, ('engShift',)) is False

def test_old_checker_refuses_unfold_e():
    ysym, lsym = _u5095()
    x, xp = W.wbase_left(ysym), W.wbase_right1(ysym)
    assert T.check_cert([], 2, ysym, lsym, 7, x, xp, ('unfoldEL', ('hnfVsDiv',))) is False
    assert T.check_cert([], 2, ysym, lsym, 7, x, xp, ('unfoldER', ('hnfVsDiv',))) is False

def test_search_e_finds_a_checked_certificate():
    ysym, lsym = _u5095()
    x, xp = W.wbase_left(ysym), W.wbase_right1(ysym)
    c = U.find_cert_e([], 2, ysym, lsym, U.TAB0, x, xp)
    assert c is not None and {'unfoldEL', 'unfoldER'} & set(T.cert_tags(c))
    assert U.check_cert_e([], 2, ysym, lsym, U.TAB0, U.FUEL_E, x, xp, c) is True

def test_lean_cert_and_depth():
    assert T.lean_cert(U5095_CERT) == '(.peel 1 (.unfoldEL (.unfoldEL (.peel 0 .hnfVsDiv))))'
    assert T.cert_depth(U5095_CERT) == 4
    assert T.cert_tags(U5095_CERT) == ['hnfVsDiv', 'peel', 'unfoldEL']

def test_fifteen_close():
    for y in SAMPLE:
        T.reset_caches()
        r = T.certify3(y)
        assert r['ok'] and r['route'] == 'templates' and r['via'] == 'closedE' and T.check_route(y, r), y

def test_yu00_certificate_regenerates():
    T.reset_caches()
    got = T.lean_cert(T.certify3(Y15[0])['cert'])
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'CombinatorCalculusPlayground',
                        'Universality', 'Sawtooth2Unfold.lean')
    line = next(l for l in open(path).read().split('\n') if l.startswith('def yU00cert : Cert :='))
    assert got.strip() == line.split(':=', 1)[1].strip()

def test_emit_closed_e(tmp_path):
    p = tmp_path / 'x.lean'
    T.emit_examples(str(p), [Y5095], prefix='yU')
    s = p.read_text()
    assert 'def yU00cert : Cert :=' in s
    assert ('theorem yU00S : Layer2Slots yU00 (lOf yU00l) 2 := Layer2Slots.ofCertE yU00R yU00sym (by decide) '
            'rfl (by decide) yU00cert (by decide)') in s

def test_earlier_routes_kept():
    for y in T.Y_TEMPLATES:
        T.reset_caches()
        assert T.certify3(y)['via'] == 'direct', y
    for y in ('S S (S S (S S (S (S (S S)) (S S))))', 'S S (S S (S (S S S) S (S S S)))',
              'S S (S S (S S)) (S S) (S (S S) S)'):         # Stage 439's Y202, Y204, Y35
        T.reset_caches()
        assert T.certify3(y)['via'] == 'closed', y
    # stage437_rerun567.jsonl row i 87 (Stage 437 via layers, q = 4; since Stage 439 via closed -- no template-route y
    # of the re-runs is on layers any more) and row i 295 (via wlayers, q = 2, 3 witnesses): closedE certifies both
    # but runs last, so they keep their pre-Stage-441 routes
    for y, via, nwit in (('S S (S S (S S)) (S S (S (S S))) S', 'closed', 2),
                         ('S S (S S (S S S) (S S S) (S S))', 'wlayers', 3)):
        T.reset_caches()
        r = T.certify3(y)
        assert (r['via'], len(r['witnesses'])) == (via, nwit), y
        assert T.check_route(y, r), y
    # i437 142 (Stage 440 via direct with 2 witnesses, a ctx and a plain one, found only in the ctx pass): closedE runs
    # after BOTH passes
    y = 'S S (S S S (S (S S S) S) S)'
    T.reset_caches()
    r = T.certify3(y)
    assert r['via'] == 'direct' and [w.get('kind', 'plain') for w in r['witnesses']] == ['ctx', 'plain']

def test_witness_free_first():
    # i437 293: the witness-free certificate wins over peel 1 (unfoldEL (peel 1 (epeel 0 (ehnfVsDiv ..) ..)))
    y = Y15[12]
    _, lsym = C.sym_round(y)
    ysym = C.sym_parse(y)
    c = U.find_cert_e([], len(lsym), ysym, lsym, U.TAB0, W.wbase_left(ysym), W.wbase_right1(ysym))
    assert c == ('peel', 1, ('unfoldEL', ('unfoldEL', ('peel', 0, ('hnfVsDiv',)))))
    assert T.witnesses_of(c) == []

def _leaf_to_arity(c):
    if c[0] in ('arity', 'hnfVsDiv', 'engShift', 'ehnfVsDiv'):
        return ('arity',)
    if c[0] in ('peel', 'hnfArg'):
        return (c[0], c[1], _leaf_to_arity(c[2]))
    if c[0] == 'epeel':
        return (c[0], c[1], _leaf_to_arity(c[2])) + c[3:]
    if c[0] in ('unfoldEL', 'unfoldER'):
        return (c[0], _leaf_to_arity(c[1]))
    return (c[0], [_leaf_to_arity(k) for k in c[1]])

def test_mutant_rejected():
    y = SAMPLE[2]
    r = T.certify3(y)
    assert r['via'] == 'closedE' and T.check_route(y, r)
    mutant = _leaf_to_arity(r['cert'])
    assert mutant != r['cert'] and not T.check_route(y, dict(r, cert=mutant))

def test_census_e_disables_witnesses():
    t = C.sym_parse('S S S (S S) (S S) S v1 v5')     # Stage 440's countdown: a tower-regular witness side
    assert T.raw_witness(t) is not None
    try:
        T.WITNESSES[0] = False
        T.reset_caches()
        assert T.raw_witness(t) is None
    finally:
        T.WITNESSES[0] = True
