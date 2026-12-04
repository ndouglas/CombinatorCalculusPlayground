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
