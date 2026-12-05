# Stage 450 tests: GF (the exposure-tracking completion, O17) and DESC-GF (Stage 449's DESC with GF at the root and at
# every node), deterministic caps only, separations re-checked by stage447_sep's independent checker.
import json
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G

HERE = os.path.dirname(os.path.abspath(__file__))
OPEN = os.path.join(HERE, 'prototypes', 'stage449', 'undecided_open.txt')
O17_CERTS = os.path.join(HERE, 'prototypes', 'stage450', 'gf_ex32.jsonl')
TW1 = 'S (S (S S) S) (S S S)'
TW2 = 'S (S S (S S S)) (S (S S S) S)'
CAND = ('S S S (S (S (S (' + TW1 + ')))) (S (S S))', 'S S S (S (S (S (' + TW2 + ')))) (S (S S))')
CONTROLS = [                                                    # convertible pairs (joinsearch confirms)
    ('(' + TW1 + ') S', '(' + TW2 + ') S'),                     # twin_app_joinable
    ('S S (S S) S S', 'S S (S S S) S'),                         # a term vs a reduct
    ('S S (S S S) S', 'S S (S S S S)'),                         # two reducts of one term
    ('S (S (S S) S S)', 'S (S (S S) (S (S S)))'),               # a term vs a reduct, under S
    ('S S (S (S S)) S', 'S S (S (S S) S)'),                     # stage447 ctrl row 2
    ('S (S S) (S (S S)) S', 'S (S (S S) S) (S (S (S S) S))'),   # stage447 ctrl row 9 (two reducts)
]
SMALL = G.Bounds(max_depth=3, gf_rungs=4, gf_max_states=3000, gf_max_trans=60000, gf_max_configs=300_000)


def _ex32():
    rows = [r for r in P.read_set(OPEN) if 'g7=exposed' in r[2]]
    assert len(rows) == 32
    return rows


def _cand():
    return P.parse(CAND[0]), P.parse(CAND[1])


@pytest.fixture(scope='module')
def cand_desc():
    t, u = _cand()
    return G.desc_gf(t, u, G.Bounds())


# --- GF on the 32 INF-different twin contexts (DESC-G0 left all 32 undecided) -----------------------------------------
def test_ex32_all_separate_on_the_original_pair():
    sizes = []
    for a, b, lab in _ex32():
        t, u = P.parse(a), P.parse(b)
        r = G.gf_separate(t, u)
        assert r.verdict == 'separated', lab
        assert r.cert.steps_t == () and r.cert.steps_u == ()  # no head steps: the original pair
        assert P.check(r.cert, t, u), lab
        sizes.append(r.cert.nstates)
    assert max(sizes) <= 200                                    # O17: 41..107 states (generic watch set)


def test_o17_ex32_certificates_accepted():
    rows = _ex32()
    recs = [json.loads(x) for x in open(O17_CERTS)]
    assert len(recs) == 32
    for rec, (a, b, lab) in zip(recs, rows):
        c = rec['cert']
        cert = P.Cert(c['sv'], tuple(map(tuple, c['trans'])), tuple(map(tuple, c['reach'])), c['q1'], c['q2'])
        assert P.check(cert, P.parse(a), P.parse(b)), lab


def test_watch_rule_on_twin_contexts():
    a, b, _ = _ex32()[0]
    W = G.watch(P.parse(a), P.parse(b))
    shown = [P.show(w) for w in W]
    assert shown[:2] == [TW2, TW1]                              # the twins first (largest), then their small NFs
    assert len(W) <= G.WATCH_CAP and all(P.is_nf(w) and w != P.S for w in W)


# --- candidate 1 ------------------------------------------------------------------------------------------------------
def test_candidate1_gf_separates():
    t, u = _cand()
    r = G.gf_separate(t, u)
    assert r.verdict == 'separated' and P.check(r.cert, t, u)


def test_candidate1_desc_gf(cand_desc):
    t, u = _cand()
    assert cand_desc.verdict == 'separated'
    assert cand_desc.stats['leaf_kind'] == 'GF-root' and cand_desc.cert.path == ()
    assert G.LEAF_KINDS == D.LEAF_KINDS + ('GF-root',) and cand_desc.stats['leaf_kind'] in G.LEAF_KINDS
    assert D.recheck(cand_desc.cert.to_json(), t, u)


def test_ex32_desc_gf_separates_where_desc_g0_did_not():
    a, b, _ = _ex32()[0]
    t, u = P.parse(a), P.parse(b)
    r = G.desc_gf(t, u, G.Bounds())
    assert r.verdict == 'separated' and D.recheck(r.cert.to_json(), t, u)


# --- convertible controls never separate ------------------------------------------------------------------------------
@pytest.mark.parametrize('a, b', CONTROLS)
def test_controls_never_separated(a, b):
    t, u = P.parse(a), P.parse(b)
    assert P.joinsearch(t, u) is True                           # convertible
    assert G.gf_separate(t, u, bounds=SMALL).verdict != 'separated'
    r = G.desc_gf(t, u, SMALL)
    assert r.verdict != 'separated' and (r.cert is None or r.cert.verdict != 'separated')


def test_control_convertible_witness_replayed():
    t, u = P.parse(CONTROLS[2][0]), P.parse(CONTROLS[2][1])
    r = G.desc_gf(t, u, SMALL)
    assert r.verdict == 'convertible'
    assert P.replay(t, r.cert.witness[0]) == P.replay(u, r.cert.witness[1])
    assert D.recheck(r.cert.to_json(), t, u)


# --- GF with an empty watch set is G_h --------------------------------------------------------------------------------
@pytest.mark.parametrize('a, b', [CAND, CONTROLS[0], CONTROLS[1], ('S (S S)', 'S S S (S S)')])
@pytest.mark.parametrize('h', [0, 1, 2])
def test_empty_watch_is_g_h(a, b, h):
    t, u = P.parse(a), P.parse(b)
    caps = G.Bounds()
    Cf, svf, q1f, q2f = G.gf_complete(t, u, h, 0, (), caps)
    Cg, svg, q1g, q2g = P._g_complete(t, u, h, P.Budget(tmax=float('inf')))
    assert (svf, q1f, q2f) == (svg, q1g, q2g)
    assert len(Cf.V) == len(Cg.V)
    assert Cf.cert(svf, q1f, q2f, 'x').trans == Cg.cert(svg, q1g, q2g, 'x').trans
    assert [v[0] for v in Cf.V] == Cg.V                         # state i of GF = (state i of G_h, the constant α)
    gf = G.gf_separate(t, u, watch=(), bounds=caps, ladder=((h, 0),))
    gh = P.separate(t, u, P.Budget(tmax=float('inf')), g_levels=(h,), v_levels=())
    assert (gf.verdict == 'separated') == (gh is not None)


# --- determinism ------------------------------------------------------------------------------------------------------
def test_determinism_byte_identical(cand_desc):
    t, u = _cand()
    assert G.desc_gf(t, u, G.Bounds()).cert.to_json() == cand_desc.cert.to_json()
    a, b, _ = _ex32()[5]
    t, u = P.parse(a), P.parse(b)
    assert G.gf_separate(t, u).cert == G.gf_separate(t, u).cert


def test_determinism_across_hash_seeds(cand_desc):
    code = ('import stage447_sep as P, stage450_gf as G; t, u = P.parse(%r), P.parse(%r); '
            'print(G.desc_gf(t, u, G.Bounds()).cert.to_json())' % CAND)
    for seed in ('1', '12345'):
        out = subprocess.run([sys.executable, '-c', code], cwd=HERE, capture_output=True, text=True, check=True,
                             env=dict(os.environ, PYTHONHASHSEED=seed)).stdout.strip()
        assert out == cand_desc.cert.to_json()


# --- certificates -----------------------------------------------------------------------------------------------------
def test_corrupted_certificate_rejected(cand_desc):
    t, u = _cand()
    obj = json.loads(cand_desc.cert.to_json())
    leaf = obj['leaf']
    bad = []
    b1 = json.loads(json.dumps(obj))
    b1['leaf']['q2'] = leaf['q1']
    bad.append(b1)
    b2 = json.loads(json.dumps(obj))
    b2['leaf']['reach'].append([leaf['q1'], leaf['q2']])
    bad.append(b2)
    b3 = json.loads(json.dumps(obj))
    b3['leaf']['trans'] = 'x'
    bad.append(b3)
    b4 = json.loads(json.dumps(obj))
    b4['leaf']['steps_t'] = ['R']
    bad.append(b4)
    for b in bad:
        assert not D.recheck(json.dumps(b), t, u)
    rejected = 0                                                # dropping transitions: some deletion must break it
    for i in range(len(leaf['trans'])):
        b = json.loads(json.dumps(obj))
        del b['leaf']['trans'][i]
        if not D.recheck(json.dumps(b), t, u):
            rejected += 1
    assert rejected >= 1
    assert not D.recheck(cand_desc.cert.to_json(), P.parse(CONTROLS[0][0]), P.parse(CONTROLS[0][1]))


# --- bounds -----------------------------------------------------------------------------------------------------------
def test_bounds_for_monotone_and_extends_stage449():
    prev = None
    for B in range(1, 8):
        bd = G.bounds_for(B)
        assert tuple(bd)[:len(D.Bounds._fields)] == tuple(D.bounds_for(B))
        if prev is not None:
            assert all(x > y for x, y in zip(bd, prev))
        prev = bd
    assert G.bounds_for(1).gf_rungs >= 8                        # round 1 = O17's full ladder
    assert len(G.ladder(40)) == 40 and len(set(G.ladder(40))) == 40
    assert G.ladder(8) == G.O17_LADDER


def test_gf_cap_reported_as_undecided():
    a, b, _ = _ex32()[0]
    t, u = P.parse(a), P.parse(b)
    r = G.gf_separate(t, u, bounds=G.Bounds(gf_max_states=20))
    assert r.verdict == 'undecided' and 'gf_states' in r.bounds_hit and r.cert is None


def test_dovetail_candidate1_and_control():
    t, u = _cand()
    r = G.desc_gf_dovetail(t, u, max_round=1)
    assert r.verdict == 'separated' and r.stats['round'] == 1 and D.recheck(r.cert.to_json(), t, u)
    t, u = P.parse(CONTROLS[2][0]), P.parse(CONTROLS[2][1])
    r = G.desc_gf_dovetail(t, u, max_round=1)
    assert r.verdict == 'convertible'
    r = G.desc_gf_dovetail(t, u, max_round=0)
    assert r.verdict == 'undecided' and 'max_round' in r.bounds_hit


def test_cli_run_and_recheck(tmp_path):
    inp = tmp_path / 'pairs.txt'
    a, b, _ = _ex32()[0]
    inp.write_text('# test\n%s | %s | cand1\n%s | %s | ex32-0\n%s | %s | ctrl\n'
                   % (CAND[0], CAND[1], a, b, CONTROLS[2][0], CONTROLS[2][1]))
    out = tmp_path / 'out.jsonl'
    G.main(['run', str(inp), '0', '3', str(out), '--max-depth', '3'])
    recs = [json.loads(x) for x in out.read_text().splitlines()]
    assert [r['verdict'] for r in recs] == ['separated', 'separated', 'convertible']
    assert all(r['checked'] for r in recs)
    assert G.recheck_file(str(out)) == (3, 0)
    recs[0]['i'], recs[1]['i'] = 1, 0                           # bound to the wrong rows
    out.write_text(''.join(json.dumps(r) + '\n' for r in recs))
    assert G.recheck_file(str(out)) == (3, 2)


# --- fix round 1: DESC-GF contains DESC-G0 ----------------------------------------------------------------------------
def _g0_sample():
    """DESC-G0 separations from Stage 449's sets: 20 refuted12 rows (a fixed stride), F(k, b) and F(j, b) rows"""
    ref = P.read_set(os.path.join(HERE, 'prototypes', 'stage449', 'refuted12.txt'))
    fkb = P.read_set(os.path.join(HERE, 'prototypes', 'stage449', 'fkb.txt'))
    rows = [(P.parse(a), P.parse(b)) for a, b, _ in ref[::len(ref) // 20][:20]]
    rows += [(P.parse(a), P.parse(b)) for a, b, lab in fkb if lab in ('F(1,0) vs F(0,0)', 'F(3,1) vs F(0,1)',
                                                                       'F(2,2) vs F(0,2)')]
    rows += [(P.fjb(1, 4), P.fjb(0, 4)), (P.fjb(2, 3), P.fjb(0, 3))]
    return rows


def test_desc_gf_contains_desc_g0_on_stage449_separations():
    rows = _g0_sample()
    assert len(rows) == 25
    for t, u in rows:
        r0 = D.desc_g0_dovetail(t, u, max_round=2)
        assert r0.verdict == 'separated', P.show(t)
        r1 = G.desc_gf_dovetail(t, u, max_round=r0.stats['round'])
        assert r1.verdict == 'separated' and r1.stats['round'] <= r0.stats['round'], P.show(t)
        assert D.recheck(r1.cert.to_json(), t, u)


def test_desc_gf_returns_desc_g0_certificate_when_root_gf_fails():
    t, u = P.fjb(1, 4), P.fjb(0, 4)
    b = G.bounds_for(1)
    assert G.gf_separate(t, u, bounds=b).verdict != 'separated'
    r = G.desc_gf(t, u, b)
    assert r.stats['phase'] == 'G0'
    assert r.cert.to_json() == D.desc_g0(t, u, D.bounds_for(1)).cert.to_json()
