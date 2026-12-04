# probes/test_stage440_ctx.py -- Stage 440: context-tower templates (the twin of Universality/TemplatesCtx.lean), the
# rotation-canonicalising extractor, the ctx witness pipeline and the EWitness rendering
import os, sys, random
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage437_templates as T
import stage440_ctx as X

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches()
    yield
    T.reset_caches()
    T.EWITNESS = False

A = C.sym_app
P = C.sym_parse
BOX = X.BOX
COUNTDOWN = 'S S S (S S) (S S) S v1 v5'
# the spike's #8 sub-engine (y[13], q = 5): not tower-regular; the plain extractor fails, context towers close it
E8 = ('S (S (S (S S) S)) (S (S (S (S S) S))) (S (S (S (S (S S) S))) (S (S (S (S S) S)) (S (S (S (S (S S) S)))))) '
      'v0')

# ---- Lean's countdownTs (Templates.lean), transcribed (cdF, cdB as in the Lean defs) ----
CDF = 'S S (S (S S) (S S)) S'
CDB = f'S ({CDF}) (S (S S S) ({CDF}))'
LEAN_COUNTDOWN = [
    (P(f'{CDF} ({CDB}) t0'), {'t0': (P(CDF), P(CDB))}),
    (P('S t0 (S (S S) (S S) S t1) t2'), {h: (P(CDF), P(CDB)) for h in ('t0', 't1', 't2')}),
    (P(f'S t0 (S (S S) (S S) S t1) (S (S S S) ({CDF}) t2)'), {h: (P(CDF), P(CDB)) for h in ('t0', 't1', 't2')}),
]

def test_countdown_embeds():
    w = T.witness(P(COUNTDOWN))
    Ts = [X.to_ctx(Tm) for Tm in w['Ts']]
    assert X.check_templates_c(Ts, w['N']) and not X.check_templates_c(Ts, w['N'] - 1)

def test_to_ctx_layer():
    Tm = (A('S', 't1'), {'t1': ('x0', 'S')})
    assert X.to_ctx(Tm) == (A('S', 't1'), {'t1': (A('x0', BOX), 'S')})

def test_box_renders_as_var_1000():
    assert BOX == 'x1000' and C.lean_sterm(BOX) == '(.var 1000)'

def test_box_never_bound():
    # Review Focus 1 (TemplatesCtx.lean rfT): at a source tower hole over S □ (□ x5) the shape hole x2 would bind □ x5
    rfT = (A('S', 't1'), {'t1': (A('S', BOX, 'x2'), 'S')})
    tab = {'t3': (A('S', BOX, A(BOX, 'x5')), 'S')}
    assert X.match_all_c(rfT, (A('S', 't3'), tab)) == []
    assert X.match_template_c(rfT, (A('S', 't3'), tab)) is None

def test_lean_alignment_examples():
    # the twin's verdicts on TemplatesCtx.lean's decide examples
    Ts = [X.to_ctx(Tm) for Tm in LEAN_COUNTDOWN]
    assert X.check_templates_c(Ts, 17) is True
    assert X.check_templates_c(Ts, 16) is False
    rfT = (A('S', 't1'), {'t1': (A('S', BOX, 'x2'), 'S')})
    assert X.match_all_c(rfT, (A('S', 't3'), {'t3': (A('S', BOX, A(BOX, 'x5')), 'S')})) == []
    assert [th for th, _ in X.match_all_c(rfT, (A('S', 't3'), {'t3': (A('S', BOX, 'x5'), 'S')}))] == \
        [{'t1': 't3', 'x2': 'x5'}]
    Cd = A('S', BOX, BOX)
    dupT = (A('S', 't1'), {'t1': (Cd, 'S')})
    assert X.match_all_c(dupT, (A('S', X.plug(Cd, X.plug(Cd, 'S'))), {})) != []
    assert X.match_all_c(dupT, (A('S', A('S', X.plug(Cd, 'S'), A('S', 'S'))), {})) == []

def test_lean_countdown_is_the_twin_witness():
    assert T.witness(P(COUNTDOWN))['Ts'] == LEAN_COUNTDOWN

def test_wf_mirrors_lean():
    good = (A('S', 't1'), {'t1': (A('S', BOX, BOX), 'S')})
    assert X.wf_template_c(good)
    assert not X.wf_template_c((A('S', BOX), {}))                          # □ in the core
    assert not X.wf_template_c((A('S', 't1'), {'t1': (A('S', BOX), BOX)}))  # □ in a base
    assert not X.wf_template_c((A('x0', 't1'), {'t1': (A('S', BOX), 'S')}))  # not S-headed
    assert not X.wf_template_c((A('S', 'x1001'), {}))                      # core index above box

def test_fresh_index_ignores_box():
    tab = {'t3': (A('S', BOX, 'x5'), 'S')}
    assert X.fresh_idx_c(A('S', 't3'), tab) == 6
    assert X.fresh_idx_c('S', {}) == 1                                      # max 1

def test_closure_refuses_fresh_reaching_box():
    # a head tower hole whose split would need the fresh index box = 1000 (the table names t999): Lean runTC refuses
    # the split, so the run fails instead of splitting
    Tm = (A('S', 't999', 'x0', 'x1'), {'t999': (A('S', BOX), 'S')})
    assert X.wf_template_c(Tm) and X.fresh_idx_c(Tm[0], Tm[1]) == X.BOX_INDEX
    ok, why = X.closure_c([Tm], 0, 10)
    assert not ok and why == 'fresh'
    assert not X.check_templates_c([Tm], 10)

def test_e_kind_c_guard_refuses_box_in_source(monkeypatch):
    # the eKind guard (eng.maxVar < box): an engine term naming x1000 (Lean box) is refused before any matching
    w = T.witness(P(COUNTDOWN))
    wc = dict(w, kind='ctx', Ts=[X.to_ctx(Tm) for Tm in w['Ts']])
    eng = X.e_kind_c(P(COUNTDOWN), wc)[1]
    wc0 = dict(wc, n0=0)
    assert X.e_kind_c(eng, wc0) is not None                                 # control: the engine itself, no box
    h, a = C.sym_spine(eng)
    boxed = A(h, *a[:-1], BOX)
    def no_match(*_):
        raise AssertionError('matched past the guard')
    monkeypatch.setattr(X, 'match_template_c', no_match)
    assert X.e_kind_c(boxed, wc0) is None

def test_rotation_canonicalises():
    # C = F[G] with F = app S □ and b = F[b']: rewritten as F over (G∘F, b')
    G = A(BOX, 'x0', BOX)
    Cx, b = A('S', G), A('S', 'x1')
    F, C2, b2 = X.rotate(Cx, b)
    assert F == [('L', 'S')]
    assert C2 == A(A('S', BOX), 'x0', A('S', BOX)) and b2 == 'x1'
    assert X.wrap(F, 't9') == A('S', 't9')
    # nothing to peel: the base does not factor through F
    assert X.rotate(Cx, A('x2', 'x1')) == ([], Cx, A('x2', 'x1'))
    # the right-hand layer app □ a
    F, C2, b2 = X.rotate(A(G, 'x3'), A('x1', 'x3'))
    assert F == [('R', 'x3')] and C2 == X.plug(G, A(BOX, 'x3')) and b2 == 'x1'

def test_rotation_merges_holes():
    # t2 over (S G, S x1) is S t3 with t3 over (G∘S, x1) -- the entry of t3 already: the holes merge
    G = A(BOX, 'x0', BOX)
    GF = X.plug(G, A('S', BOX))
    Tm = (A('S', 't2', 't3'), {'t2': (A('S', G), A('S', 'x1')), 't3': (GF, 'x1')})
    assert X.canon(Tm) == (A('S', A('S', 't3'), 't3'), {'t3': (GF, 'x1')})

def test_e8_needs_context_towers():
    t = P(E8)
    T.reset_caches(); assert T.extract_templates(t) is None       # the plain extractor fails
    w = X.witness_c(t)
    assert w and w['kind'] == 'ctx' and X.check_templates_c(w['Ts'], w['N']) and X.e_kind_c(t, w) is not None
    assert any(X.count_box(Cx) >= 2 for Tm in w['Ts'] for (Cx, _) in Tm[1].values())   # a duplicating context is used
    assert X.validate_concrete_c(w['Ts'], w['N'], 4, random.Random(7)) == 0

def test_e8_witness_mutants_rejected():
    w = X.witness_c(P(E8))
    assert not X.check_templates_c(w['Ts'], w['N'] - 1)               # N is the least closing bound
    assert X.e_kind_c(P(E8), dict(w, n0=w['n0'] + 1000)) is None

def test_fallback_only_on_non_regular(monkeypatch):
    sides, raw = [], T.raw_witness
    def recording(t, ysym=None):
        sides.append((t, ysym))
        return raw(t, ysym)
    monkeypatch.setattr(T, 'raw_witness', recording)
    for y in T.Y_TEMPLATES:
        T.reset_caches()
        r = T.certify3(y)
        assert r['ok'] and r['route'] == 'templates', y
        assert T.STATS['ctx-witness'] == 0, y
        assert all(w.get('kind', 'plain') == 'plain' for w in r['witnesses']), y
    monkeypatch.setattr(T, 'raw_witness', raw)
    # certify3 ran the chain above with the fallback OFF (certify_templates' first pass); turn it ON and re-ask a
    # tower-regular divergent side of a Y_TEMPLATES y: the witness must still be plain, no ctx witness made
    t, ysym = sides[0]
    assert T.tower_regular(t, ysym)
    saved = T.CTX_FALLBACK[0]
    try:
        T.CTX_FALLBACK[0] = True
        T.reset_caches()
        w = T.raw_witness(t, ysym)
        assert w is not None and w.get('kind') != 'ctx'
        assert T.STATS['ctx-witness'] == 0
    finally:
        T.CTX_FALLBACK[0] = saved
    T.reset_caches()
    w = T.raw_witness(P(E8))
    assert w is not None and w['kind'] == 'ctx' and T.STATS['ctx-witness'] == 1
    assert T.e_kind(P(E8), w) is not None
    wm = T.minimise_witness(w)
    assert wm['kind'] == 'ctx' and X.check_templates_c(wm['Ts'], wm['N']) and T.e_kind(P(E8), wm) is not None

def test_ewitness_rendering():
    tmpl = (A('S', 'x0', 't2'), {'t2': (A('S', 'x1'), 'S')})
    wp = {'Ts': [tmpl], 'N': 5, 'n0': 3, 'i': 0, 'm': 2}
    lw = "⟨[⟨(.app (.app .S (.var 0)) (.var 2)), [(2, (.app .S (.var 1)), .S)]⟩], 5, 3, 0, 2⟩"
    assert T.lean_witness(wp) == lw                                         # the old literal, byte-identical
    ctmpl = (A('S', 't1'), {'t1': (A('S', BOX, BOX), 'S')})
    wc = {'kind': 'ctx', 'Ts': [ctmpl], 'N': 2, 'n0': 0, 'i': 0, 'm': 1}
    lc = "⟨[⟨(.app .S (.var 1)), [(1, (.app (.app .S (.var 1000)) (.var 1000)), .S)]⟩], 2, 0, 0, 1⟩"
    assert X.lean_template_c(ctmpl) == "⟨(.app .S (.var 1)), [(1, (.app (.app .S (.var 1000)) (.var 1000)), .S)]⟩"
    assert X.lean_witness_c(wc) == lc
    with pytest.raises(ValueError):
        T.lean_witness(wc)                                                  # a ctx witness needs the EWitness form
    T.EWITNESS = True
    assert T.lean_witness(wp) == f"(.plain {lw})"
    assert T.lean_witness(wc) == f"(.ctx {lc})"

def test_earlier_routes_kept():
    # Y35 (Stage 439, Sawtooth2Closed yC02) has a not-tower-regular side: with the ctx fallback in the first pass it
    # would certify via shift; certify_templates tries the chain without the fallback first, so it keeps 'closed'
    y35 = 'S S (S S (S S)) (S S) (S (S S) S)'
    r = T.certify3(y35)
    assert r['via'] == 'closed' and T.STATS['ctx-witness'] == 0
    assert all(w.get('kind', 'plain') == 'plain' for w in r['witnesses'])
