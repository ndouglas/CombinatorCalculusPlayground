# Stage 481 tests: the generator of the survivor block of Universality/ItemLift.lean (probes/stage481_itemlift_gen.py).
#
# * the block on disk is byte-identical with the regenerated one, and regeneration does not depend on PYTHONHASHSEED;
# * neither the block nor ItemLift.lean contains `sorry` / `native_decide` / `admit`;
# * sizes are R41's: 43 states / 1,233 transitions / 83 reach pairs (leaf states 24 vs 34, 14 / 16 steps) and
#   45 / 1,323 / 133 (10 vs 34, 17 / 24 steps);
# * round trip: the emitted automata, terms and redex paths re-parse to exactly the certificates built in Python;
# * stage447_sep.check (an independent checker of TreeAut.lean's conditions) accepts both certificates and rejects
#   four negative controls each;
# * a Python mirror of the Lean generic lift (`ext` / `zStep` / `aStep` / `liftIn` over BEKW) has 43 / 45 states,
#   targets 41 / 42 and 43 / 44, and its certificates (with the generous `ext` reach) are accepted by stage447_sep.check.
import os
import re
import subprocess
import sys

import pytest

import stage447_sep as P
import stage468_hnfaut as HA
import stage481_itemlift_gen as G

HERE = os.path.dirname(os.path.abspath(__file__))


@pytest.fixture(scope='module')
def certs():
    return G.certs()


@pytest.fixture(scope='module')
def block():
    return G.emit_block()


def test_block_on_disk_matches(block):
    with open(G.OUT) as f:
        text = f.read()
    assert G.BEGIN in text and G.END in text
    assert G.splice(text, block) == text


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage481_itemlift_gen.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.BEGIN in outs[0]


def test_no_sorry(block):
    with open(G.OUT) as f:
        text = f.read()
    for bad in ('sorry', 'native_decide', 'admit'):
        assert bad not in block and bad not in text


def test_sizes(certs):
    got = [(c.nstates, len(c.trans), len(c.reach), c.q1, c.q2, ss, len(c.steps_t), len(c.steps_u)) for c, ss in certs]
    assert got == [(43, 1233, 83, 41, 42, (24, 34), 14, 16), (45, 1323, 133, 43, 44, (10, 34), 17, 24)]


def _parse_block(block, i):
    """re-parse aut<i>, sur<i>t/u, steps<i>t/u and tgt<i> from the emitted Lean text"""
    a = block.index('def aut%d : Aut where' % i)
    body = block[a:block.index('def sur%dt' % i)]
    tr = body[body.index('trans := ['):body.index('reach := [')]
    rows = re.findall(r'^    \[(.*)\]', tr, re.M)
    trans = sorted((k, int(b), int(r)) for k, row in enumerate(rows) for b, r in re.findall(r'\((\d+), (\d+)\)', row))
    rc = body[body.index('reach := ['):]
    reach = sorted((int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', rc))

    def term(name):
        m = re.search(r'^def %s : Term := (.*)$' % name, block, re.M)
        s = m.group(1).replace('(app', '(').replace('(', ' ( ').replace(')', ' ) ')
        return P.parse(s)

    def steps(name):
        j = block.index('def %s : List (List Bool) := [' % name)
        k = block.index('\n  ]', j)
        lists = re.findall(r'\[([a-z, ]*)\]', block[j + len('def %s : List (List Bool) := [' % name):k])
        return tuple(''.join('L' if w.strip() == 'true' else 'R' for w in x.split(',') if w.strip()) for x in lists)

    q = re.search(r'^def tgt%d : Nat × Nat := \((\d+), (\d+)\)$' % i, block, re.M)
    return trans, reach, term('sur%dt' % i), term('sur%du' % i), steps('steps%dt' % i), steps('steps%du' % i), \
        (int(q.group(1)), int(q.group(2))), len(rows)


def test_round_trip(block, certs):
    for i, ((t, u, _), (c, _)) in enumerate(zip(G.SURVIVORS, certs), 1):
        trans, reach, tt, uu, st, su, q, nrows = _parse_block(block, i)
        assert trans == list(c.trans) and reach == list(c.reach) and nrows == c.nstates
        assert tt == P.parse(t) and uu == P.parse(u)
        assert st == c.steps_t and su == c.steps_u
        assert q == (c.q1, c.q2)


def test_stage447_check_and_negative_controls(certs):
    for (t, u, _), (c, _) in zip(G.SURVIVORS, certs):
        T, U = P.parse(t), P.parse(u)
        assert P.check(c, T, U) is True
        bad = [c._replace(q2=c.q1), c._replace(q1=c.q2, q2=c.q1), c._replace(reach=c.reach + ((c.q1, c.q2),)),
               c._replace(steps_t=c.steps_u, steps_u=c.steps_t)]
        assert [P.check(b, T, U) for b in bad] == [False] * 4


def test_chunk_bounds_cover():
    assert G.bounds(35, 7) == [(0, 7), (7, 14), (14, 21), (21, 28), (28, 35)]
    assert G.bounds(83, 16)[-1] == (80, 83) and G.bounds(133, 16)[-1] == (128, 133)


# --- a Python mirror of the Lean generic lift (ItemLift.ext / zStep / aStep / liftIn over bekwAut) ---------------------

def _ext(trans, reach, n, f1, f2, B1, B2):
    trans = set(trans) | {(f1, b, n) for b in B1} | {(f2, b, n + 1) for b in B2}
    fresh = {(n, n), (n + 1, n + 1)} | {p for x in range(n) for p in ((x, n), (n, x), (x, n + 1), (n + 1, x))}
    return trans, set(reach) | fresh


def _lift_in(js, q1, q2, z=HA.INF):
    trans = {(a, b, HA.TAB[a][b]) for a in range(HA.N) for b in range(HA.N)}
    reach = {(a, a) for a in range(HA.N)}
    n = HA.N
    for j in js:
        trans, reach = _ext(trans, reach, n, z, z, [q1], [q2])
        q1, q2, n = n, n + 1, n + 2
        for _ in range(j):
            trans, reach = _ext(trans, reach, n, q1, q2, range(n), range(n))
            q1, q2, n = n, n + 1, n + 2
    return sorted(trans), sorted(reach), q1, q2, n


def test_generic_lift_mirror(certs):
    for (t, u, path), (c, (s1, s2)) in zip(G.SURVIVORS, certs):
        js = [j for _, j in reversed(path)]
        trans, reach, q1, q2, n = _lift_in(js, s1, s2)
        assert n == c.nstates and (q1, q2) == (c.q1, c.q2)
        assert (q1, q2) not in set(reach)
        cert = P.Cert(0, tuple(trans), tuple(reach), q1, q2, c.steps_t, c.steps_u, 'lean-mirror', n)
        assert P.check(cert, P.parse(t), P.parse(u)) is True
