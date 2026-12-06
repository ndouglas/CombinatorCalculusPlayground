# Stage 452, Task 2 tests: the K census of the engine family (stage452_kcensus). The census records are committed;
# these tests check that the .out is exactly `table` of the records, that the records cover every engine row once,
# that every 'separated' record carries a checked certificate, that every row not decided is listed, and that a
# sample of rows re-separates now with a certificate re-checked by stage449_desc.recheck (stage447_sep.check).
import json
import os
import re

import pytest

import stage447_sep as P
import stage449_desc as D
import stage452_fast as F
import stage452_kcensus as K

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'stage452_kcensus.out')
RECS = [os.path.join(K.PROTO, 'kcensus_fast.jsonl.gz'), os.path.join(K.PROTO, 'kcensus_desc.jsonl.gz')]


@pytest.fixture(scope='module')
def recs():
    return K.merged([r for r in K.load(RECS) if 'desc_rounds' not in r])[0]


@pytest.fixture(scope='module')
def descs():
    return [r for r in K.load(RECS) if 'desc_rounds' in r]


def test_table_reproduces_the_committed_out():
    assert K.table(RECS) == open(OUT).read()


def test_records_cover_every_engine_row_exactly_once(recs):
    rows = {(s, i): lab for s, i, _, _, lab in K.rows()}
    got = [(r['set'], r['i']) for r in recs]
    assert len(got) == len(set(got)) == len(rows) == 2772
    assert all(rows[(r['set'], r['i'])] == r['label'] for r in recs)


def test_every_separated_record_is_checked_and_has_its_K(recs):
    for r in recs:
        if r['verdict'] == 'separated':
            assert r['checked'] is True and r.get('rechecked', True) is True, r['label']
            assert r['fast_K'] <= F.fast_K(r['fast_round']) and r['states'] > 0, r['label']
            sep = [x for B, tr, _ in r['rounds'] for x in tr if x[1] == 'SEP']
            assert sep == [[r['fast_K'], 'SEP', r['states']]], r['label']


def test_every_row_not_decided_is_listed_in_the_out(recs):
    text = open(OUT).read()
    listed = text.split('(U) rows NOT decided')[1].split('(T) all rows')[0]
    und = [r for r in recs if r['verdict'] != 'separated']
    for r in und:
        pat = r'\b%s\s+n=%-2d p=%d %d\.%d~%d\.%d\s+%s' % (r['y'], r['n'], r['p'], *r['a'], *r['b'],
                                                       re.escape(r['verdict']))
        assert re.search(pat, listed), r['label']
    assert len(re.findall(r'^  \S+\s+n=', listed, re.M)) == len(und)


def test_min_open():
    rounds = [[1, [[0, 'merged'], [1, 'gf_states'], [2, 'same-state']], 1.0], [2, [[1, 'merged'], [3, 'SEP', 9]], 1.0]]
    assert K.min_open(rounds, 3) == []
    rounds[1][1][0] = [1, 'gf_trans']
    assert K.min_open(rounds, 3) == [1]


def _sample(recs, k=3):
    """the k cheapest separated rows with distinct K (deterministic)"""
    out, seen = [], set()
    for r in sorted((r for r in recs if r['verdict'] == 'separated'), key=lambda r: (r['states'], r['set'], r['i'])):
        if r['fast_K'] not in seen and r['states'] <= 4000:
            seen.add(r['fast_K'])
            out.append(r)
        if len(out) == k:
            break
    return out


def test_a_sample_reseparates_with_a_rechecked_certificate(recs):
    rows = {(s, i): (a, b) for s, i, a, b, _ in K.rows()}
    sample = _sample(recs)
    assert len(sample) == 3
    for r in sample:
        t, u = (P.parse(x) for x in rows[(r['set'], r['i'])])
        rounds = []
        B, g = K.fast_rounds(t, u, r['fast_round'], rounds)
        assert (g.verdict, B, g.stats['K'], g.stats['states']) == ('separated', r['fast_round'], r['fast_K'],
                                                                   r['states']), r['label']
        assert D.recheck(K.fast_cert(g, t, u).to_json(), t, u) is True


def test_fast_rounds_is_the_fast_dovetails_fast_lane(recs):
    rows = {(s, i): (a, b) for s, i, a, b, _ in K.rows()}
    r = _sample(recs, 1)[0]
    t, u = (P.parse(x) for x in rows[(r['set'], r['i'])])
    d = F.desc_gf_fast_dovetail(t, u, r['fast_round'])
    assert (d.verdict, d.stats['round'], d.stats['phase'], d.stats['fast_K'], d.stats['states']) == \
        ('separated', r['fast_round'], 'GF-fast', r['fast_K'], r['states'])


def test_a_certificate_is_bound_to_its_pair_and_to_its_transitions(recs):
    rows = {(s, i): (a, b) for s, i, a, b, _ in K.rows()}
    r = _sample(recs, 1)[0]
    t, u = (P.parse(x) for x in rows[(r['set'], r['i'])])
    _, g = K.fast_rounds(t, u, r['fast_round'], [])
    j = K.fast_cert(g, t, u).to_json()
    assert D.recheck(j, t, u) is True
    assert D.recheck(j, u, t) is False                   # bound to the other orientation of the pair
    obj = json.loads(j)
    bad = []
    o = json.loads(j)
    o['leaf']['trans'] = o['leaf']['trans'][1:]          # a transition dropped
    bad.append(o)
    o = json.loads(j)
    n = o['leaf']['nstates']
    o['leaf']['trans'] = [[x, y, (q + 1) % n] for x, y, q in o['leaf']['trans']]   # every target redirected
    bad.append(o)
    assert all(o != obj for o in bad)
    for o in bad:
        assert D.recheck(json.dumps(o), t, u) is False


def test_engine_ext_set_regenerates_the_committed_file():
    import stage452_sets as T
    assert T.render(T.rows_for('engine-ext'), 'engine-ext') == open(os.path.join(K.PROTO, 'engine_ext.txt')).read()


def test_engine_rows_reach_n_10_with_b_at_most_4():
    keys = {(K.parse_label(lab)[1], K.parse_label(lab)[2]) for _, _, _, _, lab in K.rows()}
    assert keys == {(n, p) for n in range(11) for p in (1, 2, 3)}
    assert max(K.maxb(lab) for _, _, _, _, lab in K.rows()) == 4


def test_desc_records_belong_to_rows_the_fast_lane_separated_at_round_2_or_later(recs, descs):
    by = {(r['set'], r['i']): r for r in recs}
    for d in descs:
        r = by[(d['set'], d['i'])]
        assert r['verdict'] == 'separated' and r['fast_round'] >= 2, d['label']
        assert [B for B, *_ in d['desc_rounds']] == list(range(1, len(d['desc_rounds']) + 1))
        assert len(d['desc_rounds']) <= r['fast_round'] - 1
        if d.get('desc_sep_round') is not None:
            assert d['checked'] is True


def test_dovetail_round_rules():
    r = {'fast_round': 1}
    assert K.dovetail_round(r, None) == (1, 'fast')
    r = {'fast_round': 3}
    assert K.dovetail_round(r, None) == (3, '<=')
    assert K.dovetail_round(r, {'desc_complete': False}) == (3, '<=')
    assert K.dovetail_round(r, {'desc_complete': True, 'desc_sep_round': None}) == (3, 'fast')
    assert K.dovetail_round(r, {'desc_complete': True, 'desc_sep_round': 2}) == (2, 'desc')


def test_merged_supersedes_only_budget_stops():
    a = {'set': 's', 'i': 0, 'verdict': 'timeout', 'y': 'y', 'n': 0, 'p': 1}
    b = dict(a, verdict='separated')
    cur, old = K.merged([a, b])
    assert cur == [b] and old == [a]
    with pytest.raises(ValueError):
        K.merged([b, a])


def test_base_law():
    assert K.base_law([1, 1], [0, 1]) == 5                  # same tooth: b + 5 - p
    assert K.base_law([4, 4], [3, 4]) == 8
    assert K.base_law([3, 4], [0, 4]) == 6
    assert K.base_law([0, 1], [2, 2]) == 4                  # next tooth
    assert K.base_law([0, 1], [0, 3]) is None


def test_a_round_2_row_reseparates_at_round_2(recs):
    """yX03 (1,3)~(0,3): every rung K <= 6 of round 1 finishes without separating; (0, 7) separates in round 2"""
    rows = {(s, i): (a, b) for s, i, a, b, _ in K.rows()}
    (r,) = [r for r in recs if r['label'].startswith('K-recur:yX03;s0=(1,1);n=7;p=1;1.3~0.3:')]
    assert (r['verdict'], r['fast_round'], r['fast_K'], r['min_open']) == ('separated', 2, 7, [])
    t, u = (P.parse(x) for x in rows[(r['set'], r['i'])])
    rounds = []
    B, g = K.fast_rounds(t, u, 2, rounds)
    assert (B, g.stats['K'], g.stats['states']) == (2, 7, r['states'])
    assert rounds[0][1] == r['rounds'][0][1]                     # round 1's tries, outcome by outcome
    assert D.recheck(K.fast_cert(g, t, u).to_json(), t, u) is True
