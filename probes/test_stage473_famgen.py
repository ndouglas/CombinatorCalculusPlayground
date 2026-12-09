# Stage 473 tests: the generator of Universality/TowerFamily.lean (probes/stage473_famgen.py).
#
# The C30 tower family F_k[z] = S S S (S^k z) (S (S S)) (S^k z = S (S (... (S z))), k wrappers; k = 3 is C30's C0),
# twin pairs P1 (twin1 / twin2 of Twins.lean), P2 and P4: ONE family-GF automaton per pair (Stage 472 R35, tower
# quotient m = 2), emitted as `TreeAut.autF` / `autF2` / `autF4`:
# * regeneration is byte-identical with the block on disk, and independent of PYTHONHASHSEED;
# * the emitted literal re-parses to an automaton passing TreeAut.lean's Boolean checks (closedS, reachClosed);
# * k = 3 is C0 (the t1 / t2 of TreeAut.lean); the tower run sets are a fixed point from k = 3;
# * the automaton separates F_k[twin1] / F_k[twin2] at the emitted states for k = 2..12, and stage447_sep.check accepts
#   those certificates for k = 2..6; k = 1 has no run (not claimed).
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage473_famgen as G

HERE = os.path.dirname(os.path.abspath(__file__))


TWS = ('P1', 'P2', 'P4')


@pytest.fixture(scope='module', params=TWS)
def d(request):
    return G.build(request.param)


def test_block_on_disk_matches(d):
    assert G.block_on_disk(d.tw) == G.emit(d)


@pytest.mark.parametrize('tw', TWS)
def test_regeneration_hashseed_independent(tw):
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage473_famgen.py'), '--twin', tw,
                                    '--emit'], env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.begin(tw) in outs[0]


def test_sizes(d):
    assert (d.n, len(d.trip), len(d.reach)) == {'P1': (30, 95, 66), 'P2': (31, 96, 67), 'P4': (35, 104, 71)}[d.tw]


def test_reparsed_block_passes_lean_checks(d):
    sv, T, R = G.reparse(G.emit(d))
    assert sv == d.sv == 0
    nconf, bad = G.closedS(sv, T)
    assert nconf > 0 and bad == 0
    assert G.reachClosed(sv, T, R) == 0


def test_k3_is_c0():
    """Python-side sanity check against hand-typed C30 terms; the authoritative check is the Lean `rfl` fam₁_three / fam₂_three."""
    assert G.fam(3, G.twins('P1')[0]) == P.parse('S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))')
    assert G.fam(3, G.twins('P1')[1]) == P.parse('S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))')


def test_tower_fixed_point(d):
    for z in G.twins(d.tw):
        sets = [G.runs_set(d, G.tower(k, z)) for k in range(3, 15)]
        assert all(s == sets[0] for s in sets) and sets[0]
        assert G.step_set(d, sets[0]) == sets[0]


def test_separates_k_2_to_12(d):
    x, y = G.twins(d.tw)
    for k in range(2, 13):
        q1, q2 = d.q2 if k == 2 else d.q3
        assert q1 in G.runs_set(d, G.fam(k, x)) and q2 in G.runs_set(d, G.fam(k, y))
        assert (q1, q2) not in set(d.reach)


def test_stage447_check_accepts(d):
    x, y = G.twins(d.tw)
    for k in range(2, 7):
        q1, q2 = d.q2 if k == 2 else d.q3
        cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage473', d.n)
        assert P.check(cert, G.fam(k, x), G.fam(k, y)) is True, k


def test_k1_has_no_run(d):
    x, _ = G.twins(d.tw)
    assert G.runs_set(d, G.fam(1, x)) == set()
