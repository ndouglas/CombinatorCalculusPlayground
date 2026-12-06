# Stage 451 tests: the sound joiner (DESC-GF's convertible half). Every `convertible` verdict rests on a witness
# (steps_t, steps_u) that stage447_sep.replay turns into one common term on the ORIGINAL pair.
import json
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage451_join as J

HERE = os.path.dirname(os.path.abspath(__file__))
PAIRS17 = os.path.join(HERE, 'prototypes', 'stage451', 'pairs17.txt')
RESIDUE = os.path.join(HERE, 'prototypes', 'stage450', 'undecided_open.txt')
TWIN_ROWS = (103, 168, 174, 180, 192, 229, 279, 285, 304, 366)    # 1-based residue rows P18's plain joiner misses


def _pairs17():
    out = []
    for line in open(PAIRS17):
        a, b = line.strip().split(' | ')
        out.append((P.parse(a), P.parse(b)))
    assert len(out) == 17
    return out


def _residue():
    rows = P.read_set(RESIDUE)
    assert len(rows) == 386
    return rows


def _replays(t, u, w):
    return P.replay(t, w.steps_t) == P.replay(u, w.steps_u)


@pytest.fixture(scope='module')
def w17():
    return [(t, u, J.join(t, u)) for t, u in _pairs17()]


# --- the 17 Stage 413 "inf-differs" pairs (P18: all convertible) ------------------------------------------------------
def test_the_17_join(w17):
    assert all(w is not None for _, _, w in w17)


def test_the_17_witnesses_replay(w17):
    assert all(_replays(t, u, w) for t, u, w in w17)


def test_the_17_reach_one_common_term(w17):
    commons = {P.show(P.replay(t, w.steps_t)) for t, _, w in w17}
    assert len(commons) == 1                                    # the joiner: all 8 terms meet in one 27,421-leaf term


# --- the Stage 450 residue -------------------------------------------------------------------------------------------
@pytest.mark.parametrize('row', list(range(1, 387, 20)) + [103, 366])
def test_residue_sample_joins(row):
    a, b, lab = _residue()[row - 1]
    t, u = P.parse(a), P.parse(b)
    w = J.join(t, u)
    assert w is not None, lab
    assert _replays(t, u, w), lab


def test_twin_rows_need_an_application_rule():
    a, b, _ = _residue()[TWIN_ROWS[0] - 1]
    t, u = P.parse(a), P.parse(b)
    assert J.join(t, u, J.Bounds(rules=('plain',))) is None
    w = J.join(t, u)
    assert w is not None and w.rule in ('generic', 'twin')


def test_twin_mode_alone_produces_a_witness():
    a, b, _ = _residue()[TWIN_ROWS[0] - 1]
    t, u = P.parse(a), P.parse(b)
    w = J.join(t, u, J.Bounds(rules=('twin',)))
    assert w is not None and w.rule == 'twin' and _replays(t, u, w)


# --- separated pairs never join --------------------------------------------------------------------------------------
@pytest.mark.parametrize('setname,i', [('cand', 0), ('refuted', 0), ('refuted', 1), ('saw', 0)])
def test_separated_pairs_never_join(setname, i):
    a, b, _ = P.read_set(setname)[i]
    t, u = P.parse(a), P.parse(b)
    assert G.desc_gf_dovetail(t, u, 1).verdict == 'separated'
    assert J.join(t, u) is None


# --- witnesses: checking and corruption ------------------------------------------------------------------------------
def test_check_accepts_witness(w17):
    t, u, w = w17[0]
    assert J.check(t, u, w)
    assert J.check(t, u, J.Witness.from_json(w.to_json()))


@pytest.mark.parametrize('how', ['drop', 'bad-path', 'swap', 'other-pair', 'bad-char'])
def test_corrupted_witness_rejected(w17, how):
    t, u, w = w17[0]
    if how == 'drop':
        w = w._replace(steps_t=w.steps_t[:-1])
    elif how == 'bad-path':
        w = w._replace(steps_u=w.steps_u[:5] + ('RRRRRRRRRRRRRRRRRRRRRRRRRRRR',) + w.steps_u[6:])
    elif how == 'bad-char':
        w = w._replace(steps_t=('X',) + w.steps_t)
    elif how == 'swap':
        w = w._replace(steps_t=w.steps_u, steps_u=w.steps_t)
    else:
        t, u = w17[5][0], w17[5][1]
    assert not J.check(t, u, w)


def test_identical_terms_join_with_empty_witness():
    t = P.parse('S (S S) S')
    w = J.join(t, t)
    assert w is not None and w.steps_t == () and w.steps_u == ()


# --- determinism -----------------------------------------------------------------------------------------------------
def test_determinism_byte_identical(w17):
    t, u, w = w17[3]
    assert J.join(t, u).to_json() == w.to_json()


def test_determinism_across_hash_seeds():
    code = ('import stage447_sep as P, stage451_join as J\n'
            'a, b, _ = P.read_set(%r)[%d]\n'
            'print(J.join(P.parse(a), P.parse(b)).to_json())\n') % (RESIDUE, TWIN_ROWS[0] - 1)
    outs = set()
    for seed in ('0', '1', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed)
        outs.add(subprocess.run([sys.executable, '-c', code], cwd=HERE, env=env, capture_output=True, text=True,
                                check=True).stdout)
    assert len(outs) == 1


def test_bounds_for_monotone():
    for B in range(1, 5):
        lo, hi = J.bounds_for(B), J.bounds_for(B + 1)
        assert all(x < y for x, y in zip(lo[:-1], hi[:-1]))
        assert lo.rules == hi.rules


def test_budget_reported_as_none():
    t, u = _pairs17()[0]
    assert J.join_detail(t, u, J.Bounds(max_calls=3, rules=("plain",))) == (None, {"plain": "max_calls"})


# --- integration: DESC-GF's convertible half -------------------------------------------------------------------------
def test_dovetail_convertible_by_join(w17):
    t, u, _ = w17[0]
    r = J.desc_gf_join_dovetail(t, u, 1)
    assert r.verdict == 'convertible'
    assert r.stats['phase'] == 'JOIN' and r.stats['round'] == 1
    assert D.recheck(r.cert.to_json(), t, u)


def test_dovetail_separated_unchanged():
    a, b, _ = P.read_set('cand')[0]
    t, u = P.parse(a), P.parse(b)
    r, r0 = J.desc_gf_join_dovetail(t, u, 1), G.desc_gf_dovetail(t, u, 1)
    assert r.verdict == 'separated'
    assert r.cert.to_json() == r0.cert.to_json()
    assert r.stats['round'] == r0.stats['round']


# --- the committed correction census ---------------------------------------------------------------------------------
JOIN_RESID = os.path.join(HERE, 'prototypes', 'stage451', 'join_resid.jsonl.gz')


def test_committed_residue_witnesses_all_386_replay():
    recs = J.load(JOIN_RESID)
    assert sorted(r['i'] for r in recs) == list(range(386)) and all(r['joined'] for r in recs)
    assert J.recheck(JOIN_RESID) == (386, 386, 386)


def test_cli_dovetail_and_recheck(tmp_path):
    out = str(tmp_path / 'd.jsonl')
    J.main(['dovetail', RESIDUE, out, '1', '--start', '102', '--count', '2'])
    recs = J.load(out)
    assert [(r['verdict'], r['phase'], r['round'], r['checked']) for r in recs] == [('convertible', 'JOIN', 1, True)] * 2
    out2 = str(tmp_path / 'c.jsonl')
    J.main(['census', 'joinedctrl', out2, '--start', '0', '--count', '5'])
    assert J.recheck(out2) == (5, 5, 5)


def test_committed_control_records_crosstab():
    tab = J.crosstab(os.path.join(HERE, 'prototypes', 'stage451', 'join_controls.jsonl.gz'),
                     os.path.join(HERE, 'prototypes', 'stage451', 'v450_verdicts.tsv.gz'))
    joined_sep = sum(n for c in tab.values() for (v, j), n in c.items() if v.startswith('separated') and j == 'joined')
    undecided_not = sum(n for c in tab.values() for (v, j), n in c.items() if v == 'undecided' and j == 'not')
    sep = sum(n for c in tab.values() for (v, j), n in c.items() if v.startswith('separated'))
    assert (joined_sep, undecided_not, sep) == (0, 0, 30966)
