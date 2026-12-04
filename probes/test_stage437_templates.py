# probes/test_stage437_templates.py
import os, sys, random
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage435_wbase as W
import stage436_shiftat as S6
import stage437_templates as T

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches()
    yield
    T.reset_caches()

# the survey's c-countdown engine (survey_report.md section 3): a D-element of the 801-y survey, closed but for two atoms
COUNTDOWN = 'S S S (S S) (S S) S v1 v5'
# the first three y (terms(n) order, n <= 10) with certify2 not ok and certify3 route 'templates' (Step 4's scan)
Y_TMPL = ['S S (S (S (S S S)) S (S S))', 'S S (S (S (S S)) S (S S) S)', 'S S (S (S (S (S S S))) S S)']

def countdown_witness():
    w = T.witness(C.sym_parse(COUNTDOWN))
    assert w is not None
    return w

def test_checker_accepts_countdown_family():
    t = C.sym_parse(COUNTDOWN)
    Ts = T.extract_templates(t)
    assert Ts and T.check_templates(Ts, T.TMPL_N)
    Tm, N = T.minimise(Ts, T.TMPL_N)
    assert 1 <= len(Tm) <= len(Ts) and N <= T.TMPL_N
    assert T.check_templates(Tm, N)

def test_checker_rejects_mutants():
    w = countdown_witness()
    Ts, N = w['Ts'], w['N']
    assert T.check_templates(Ts, N)
    assert not T.check_templates(Ts, N - 1)                 # N is the minimised bound
    assert len(Ts) >= 2
    assert not T.check_templates(Ts[:-1], N)                # a template dropped (the start template stays first)
    # one tower occurrence one layer taller (offset + 1): some such sets stay closed (a different, still sound set),
    # the others must be rejected
    mutants = T.offset_mutants(Ts)
    assert sum(not T.check_templates(m, N) for m in mutants) >= 1

def tower(f, b, k):
    for _ in range(k):
        b = C.sym_app(f, b)
    return b

def test_strict_tower_binding():
    # t0 = (S t1)^k S with t1 = S^j S: every layer of t0 carries the SAME inner tower t1
    tmpl = (C.sym_app('S', 'x0', 't2'), {'t2': (C.sym_app('S', 't3'), 'S'), 't3': ('S', 'S')})
    t2, t3 = tower('S', 'S', 2), tower('S', 'S', 3)
    same = C.sym_app('S', 'v0', tower(C.sym_app('S', t2), 'S', 3), 'v9')
    mixed = C.sym_app('S', 'v0', C.sym_app(C.sym_app('S', t2), tower(C.sym_app('S', t3), 'S', 2)), 'v9')
    r = T.match_template(tmpl, (same, {}), {})
    assert r is not None and r[1] == ['v9'] and r[0]['x0'] == 'v0'
    assert T.match_template(tmpl, (mixed, {}), {}) is None
    # a repeated tower hole in the core must match the same source subterm
    rep = (C.sym_app('S', 't1', 't1'), {'t1': ('S', 'S')})
    assert T.match_template(rep, (C.sym_app('S', t2, t2), {}), {}) is not None
    assert T.match_template(rep, (C.sym_app('S', t2, t3), {}), {}) is None
    # a source tower hole in a layer counts as its own subterm: equal holes match, different holes do not
    tab = {'t7': ('S', 'S'), 't8': ('S', 'S')}
    assert T.match_template(rep, (C.sym_app('S', 't7', 't7'), tab), {}) is not None
    assert T.match_template(rep, (C.sym_app('S', 't7', 't8'), tab), {}) is None

def test_twin_lean_alignment():
    # Lean matchT: every tower hole of the template must be bound by the match (t5 is not reachable from the core)
    t2 = tower('S', 'S', 2)
    reach = (C.sym_app('S', 'x0', 't1'), {'t1': ('S', 'S')})
    unreach = (C.sym_app('S', 'x0', 't1'), {'t1': ('S', 'S'), 't5': ('S', 'S')})
    s = C.sym_app('S', 'v0', t2)
    assert T.match_template(reach, (s, {}), {}) is not None
    assert T.match_template(unreach, (s, {}), {}) is None
    # one Lean index space: a shape hole x<n> and a tower hole t<n> are the same var n -> malformed
    clash = (C.sym_app('S', 'x1', 't1', 'S'), {'t1': ('S', 'S')})
    assert T.closure([clash], 0, 10) == (False, 'malformed')
    # the committed 567 list reproduces the jsonl's indexing
    ys = [y for _, y in T.read_list(T.LIST567)]
    assert len(ys) == 567
    import json
    for line in open(T.RERUN):
        r = json.loads(line)
        assert ys[r['i']] == r['y']

def test_witness_mutants():
    t = C.sym_parse(COUNTDOWN)
    w = countdown_witness()
    k = T.e_kind(t, w)
    assert k is not None and k[0] == 'ediv' and k[3] is w
    assert T.e_kind(t, dict(w, n0=w['n0'] + 1)) is None
    assert T.e_kind(t, dict(w, m=w['m'] + 1)) is None
    assert T.e_kind(t, dict(w, N=w['N'] - 1)) is None
    assert T.e_kind(t, dict(w, i=len(w['Ts']))) is None

def test_forty_census_y_unchanged():
    for y, _ in C.ys_table():
        r1, r3 = W.certify1(y), T.certify3(y)
        assert r3['ok'] and r3['route'] in ('shift', 'direct') and r3['route'] == r1['route'] and r3['witnesses'] == []

def test_three_template_y():
    assert Y_TMPL == T.Y_TEMPLATES
    for y in Y_TMPL:
        assert not W.certify1(y)['ok'] and not S6.certify2(y)['ok']
        r = T.certify3(y)
        assert r['ok'] and r['route'] == 'templates' and r['via'] in ('shift', 'direct', 'layers', 'wlayers')
        assert r['witnesses'] and T.check_route(y, r)
    assert T.classify3(Y_TMPL[0]) == 'ok:templates'

def test_concrete_validation_sample():
    for y in (Y_TMPL[0], Y_TMPL[2]):              # the two fast ones (3 witnesses each)
        r = T.certify3(y)
        for k, w in enumerate(r['witnesses']):
            assert T.validate_concrete(w['Ts'], w['N'], 20, random.Random(437 + k)) == 0

def test_census_classes_small():
    t3, t2 = T.census(7), S6.census(7)
    assert sum(t3.values()) == sum(t2.values()) == 1 + 1 + 2 + 5 + 14 + 42 + 132
    assert t3 == t2                               # every y <= 7 leaves is decided before the template route
    assert not any(k == 'ok:templates' for (_, k) in t3)
    assert set(k for (_, k) in t3) <= {'ok:shift', 'ok:direct', 'ok:layers', 'ok:wlayers', 'round:hnf',
                                        'round:Whead', 'round:limit', 'slots:noH', 'slots:noW'}

def test_lean_renderers():
    tmpl = (C.sym_app('S', 'x0', 't2'), {'t2': (C.sym_app('S', 'x1'), 'S')})
    assert T.lean_template(tmpl) == \
        "⟨(.app (.app .S (.var 0)) (.var 2)), [(2, (.app .S (.var 1)), .S)]⟩"
    w = {'Ts': [tmpl], 'N': 5, 'n0': 3, 'i': 0, 'm': 2}
    lw = "⟨[⟨(.app (.app .S (.var 0)) (.var 2)), [(2, (.app .S (.var 1)), .S)]⟩], 5, 3, 0, 2⟩"
    assert T.lean_witness(w) == lw
    c = ('epeel', 1, ('unfoldL', [('hnfVsDiv',), ('ehnfVsDiv', w)]), w, None)
    assert T.lean_cert(c) == f"(.epeel 1 (.unfoldL [.hnfVsDiv, (.ehnfVsDiv {lw})]) (some {lw}) none)"
    assert T.lean_cert(('peel', 0, ('engShift',))) == "(.peel 0 .engShift)"
