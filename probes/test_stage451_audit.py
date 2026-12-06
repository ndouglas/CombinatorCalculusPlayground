"""Stage 451 audit: the corrected lazy comparison (stage413_lazy.lazy_compare_shared, stage451_audit.hc_compare).

The 17 P18 pairs (convertible, replayed witnesses in Task 1) 'differ' under the old comparison only by the permanent-item
count of a no-hnf node; the corrected one agrees to the full 600-node budget. Pairs that Stage 450 separated by checked
certificates still differ under it (both the 'unaffected' kind and pairs whose old first difference was an L-count
mismatch). Run alone under memguard: ~10 s, < 300 MB.
"""
import gzip
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import stage413_inf as I
import stage413_lazy as L
import stage451_audit as A

P17 = os.path.join(HERE, 'prototypes', 'stage451', 'pairs17.txt')
V450 = os.path.join(HERE, 'prototypes', 'stage451', 'v450_verdicts.tsv.gz')
# refuted12 rows whose old first difference is an L-count mismatch but which differ later (buckets413), and rows whose
# old first difference is not an L-L mismatch; all Stage 450 certificate-separated
STILL_DIFFER = (1175, 1702, 4294, 4515)
UNAFFECTED = (0, 2, 3)


def _pairs17():
    return [l.strip().split(' | ') for l in open(P17) if l.strip()]


def _v450_refuted12():
    v = {}
    with gzip.open(V450, 'rt') as f:
        for line in f:
            if line.startswith('#'):
                continue
            s, i, verd, *_ = line.rstrip('\n').split('\t')
            if s == 'refuted12':
                v[int(i)] = verd
    return v


def test_old_compare_differs_on_the_17():
    P = _pairs17()
    assert len(P) == 17
    for a, b in P:
        r = L.lazy_compare(A.parse412(a), A.parse412(b), 600); I.reset()
        assert r[0] == 'differs' and r[2][0] == 'L' and r[3][0] == 'L' and r[2] != r[3]


def test_shared_compare_agrees_on_the_17():
    P = _pairs17()
    assert len(P) == 17
    for a, b in P:
        r = L.lazy_compare_shared(A.parse412(a), A.parse412(b), 600); I.reset()
        assert r == ('agree', 600)


def test_shared_compare_differs_on_certificate_separated_rows():
    rows = A.read_refuted12(); v = _v450_refuted12()
    for i in STILL_DIFFER + UNAFFECTED:
        assert v[i].startswith('separated')
        a, b, _ = rows[i]
        r = A.screen413(A.parse412(a), A.parse412(b)); I.reset()
        assert r['new'][0] == 'differs'
        assert r['cls'] == ('artefact-still-differs' if i in STILL_DIFFER else 'unaffected')


def test_screen_shortcut_matches_a_full_corrected_run():
    rows = A.read_refuted12()
    for i in STILL_DIFFER + UNAFFECTED:
        t, u = A.parse412(rows[i][0]), A.parse412(rows[i][1])
        r = A.screen413(t, u); full = L.lazy_compare_shared(t, u, 600); I.reset()
        assert r['new'][:2] == list(full[:2])


def test_hc_port_matches_stage416_hc_and_agrees_on_a_17_pair():
    import stage416_hc as H
    from stage417_decreasing import parse
    a, b = _pairs17()[0]
    t, u = parse(a), parse(b)
    old = A.hc_compare(H, t, u, 600, False)
    assert old[:2] == H.lazy_compare(t, u, 600)
    assert A.screen_pair(H, t, u, 600)['cls'] == 'artefact-agrees'
    H.reset()
