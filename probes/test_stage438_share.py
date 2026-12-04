# probes/test_stage438_share.py -- Stage 438: the share extractor mode (offset-linked tower heights as one hole plus
# explicit layers), the minimise fix, and the re-run output path
import os, sys, random, json
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage437_templates as T

HERE = os.path.dirname(os.path.abspath(__file__))
# the 26 linked-height rejects of the Stage 437 survey (tag<TAB>term)
REJECTS = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'stage438_rejects.txt'))]

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches()
    yield
    T.reset_caches()

def occurrences(t, a):
    """occurrences of the atom a in the tree t (shared subterms counted once per occurrence)"""
    n, stack = 0, [t]
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            stack.append(u[1]); stack.append(u[2])
        else:
            n += u == a
    return n

def hole_counts(Tm):
    core, tows = Tm
    return {h: occurrences(core, h) for h in tows}

def shares(Ts):
    """some template of Ts mentions one of its tower holes at least twice in its core"""
    return any(n >= 2 for Tm in Ts for n in hole_counts(Tm).values())

# rej192, rej196, rej197: Stage 437's pos mode closes them in this window (share comes last, so the old witness stands)
OLD_MODE = {'rej192', 'rej196', 'rej197'}

@pytest.mark.parametrize('tag,term', REJECTS, ids=[tag for tag, _ in REJECTS])
def test_share_rejects(tag, term):
    t = C.sym_parse(term)
    w = T.witness(t)
    assert w is not None, tag
    assert T.check_templates(w['Ts'], w['N']) and T.e_kind(t, w) is not None, tag
    assert T.validate_concrete(w['Ts'], w['N'], 6, random.Random(7)) == 0, tag
    if tag in OLD_MODE:
        # the old witness stands, and the share mode closes the term too, with a shared hole
        assert T.STATS['share-witness'] == 0, tag
        share = [Ts for mode, Ts in T.candidate_sets(t) if mode == 'share']
        assert any(T.check_templates(Ts, T.TMPL_N) and shares(Ts) for Ts in share), tag
    else:
        assert T.STATS['share-witness'] == 1, tag
        assert shares(w['Ts']), tag   # a shared hole is used

def test_old_modes_first():
    # the countdown engine is closed by an old mode: the share candidates come last and are never the accepted one
    t = C.sym_parse('S S S (S S) (S S) S v1 v5')
    modes = [m for m, _ in T.candidate_sets(t)]
    k = modes.index('share')
    assert k >= 1 and all(m != 'share' for m in modes[:k]) and all(m == 'share' for m in modes[k:])
    T.STATS.clear()
    assert T.witness(t) is not None and T.STATS['share-witness'] == 0

def test_minimise_regression():
    # (A3) section 3: on y 266 the minimised witness had N one too small (last match right after a split) and the
    # twin rejected its own route
    r = T.certify3('S S (S (S S (S S S)) S (S (S S)))')
    assert r['ok'] and r['route'] == 'templates' and T.check_route('S S (S (S S (S S S)) S (S (S S)))', r)
    for w in r['witnesses']:
        assert T.check_templates(w['Ts'], w['N'])

def test_rerun_output_path(tmp_path):
    out = tmp_path / 'r.jsonl'
    before = open(T.RERUN, 'rb').read()
    lst = tmp_path / 'l.txt'
    lst.write_text(open(os.path.join(HERE, 'stage438_list235.txt')).readlines()[0])
    T.rerun567(0, str(lst), str(out))
    assert out.exists() and open(T.RERUN, 'rb').read() == before
    assert json.loads(out.read_text())['i437'] == 0   # the 235 list's first y is Stage 437's i 0
    assert sum(1 for _ in open(os.path.join(HERE, 'stage438_list235.txt'))) == 235

def test_emit_prefix(tmp_path):
    p = tmp_path / 'x.lean'
    T.emit_examples(str(p), ['S S (S (S S S) S (S (S S)))'], prefix='yS')
    s = p.read_text()
    assert 'def yS00 : Term' in s and 'theorem yS00S' in s and 'yT00' not in s
