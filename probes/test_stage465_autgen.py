# Stage 465, Task 1 tests: the generator of Universality/UniformSep.lean (probes/stage465_autgen.py).
#
# The yX03 uniform phase automaton (stage461_phase.uniform_build, base PhiAbs, K = 4, M = 4) renumbered canonically
# and emitted as `TreeAut.autX03` plus the small tables the Lean proof reads (towTab, zTab, phTab, ssSt, ySt):
# * regeneration is byte-identical with the block on disk, and independent of PYTHONHASHSEED;
# * the emitted literal re-parses to an automaton passing TreeAut.lean's Boolean checks (closedS, reachClosed);
# * the renumbered automaton separates all 33 stage452_kcensus rows of yX03, each accepted by stage447_sep.check;
# * the tables: towers are periodic with period 2M = 8 above height 0, the engine phase table depends only on the
#   tower classes and equals stage461_phase.phase_of_engine, the four Z states are pairwise outside reach, and the
#   phase along the head stream from (1, 1) is n mod 4 for n <= 200.
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage461_phase as Z
import stage465_autgen as G

HERE = os.path.dirname(os.path.abspath(__file__))


@pytest.fixture(scope='module')
def d():
    return G.build()


def test_block_on_disk_matches(d):
    assert G.block_on_disk() == G.emit(d)


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '12345'):
        env = dict(os.environ, PYTHONHASHSEED=seed)
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage465_autgen.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.BEGIN in outs[0]


def test_sizes(d):
    assert (d.n, len(d.trip), len(d.reach)) == (282, 903, 508)
    assert d.sv == 0


def test_reparsed_block_passes_lean_checks(d):
    sv, T, R = G.reparse(G.emit(d))
    assert sv == d.sv
    nconf, bad = G.closedS(sv, T)
    assert nconf > 0 and bad == 0
    assert G.reachClosed(sv, T, R) == 0


def test_census_rows_separated(d):
    rows = Z.y_rows('yX03')
    assert len(rows) == 33
    for n, p, lab, t, u in rows:
        (q1,), (q2,) = G.runs_set(d, t), G.runs_set(d, u)
        cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage465', d.n)
        assert P.check(cert, t, u) is True, lab


def test_tower_periodic(d):
    for h in range(41):
        assert G.runs_set(d, G.tower(h)) == {d.towTab[G.tcls(h)]}
    assert len(set(d.towTab)) == 9


def test_engine_table(d):
    y = Z.kernel_y('yX03').term
    for J in range(20):
        for b in range(20):
            assert G.runs_set(d, P.fjb(J, b, y)) == {d.zTab[d.phTab[G.tcls(J)][G.tcls(b + 1)]]}
    for cJ in range(9):
        for hb in range(1, 9):
            assert d.phTab[cJ][hb] == Z.phase_of_engine(cJ, hb - 1, 3, 4)


def test_z_states_separated(d):
    R = set(d.reach)
    for a in range(4):
        for b in range(4):
            assert ((d.zTab[a], d.zTab[b]) in R) == (a == b)


def test_stream_phase(d):
    j, b = 1, 1
    for n in range(201):
        assert d.phTab[G.tcls(j + 1)][G.tcls(b + 1)] == n % 4
        j, b = (j - 1, b) if j > 0 else (b + 1, b + 1)
