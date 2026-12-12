# Stage 485 tests: the generator of Universality/PQFamily.lean (probes/stage485_pqgen.py).
#
# The (P Q)^n family of R43 §3 / R44 §1.2: A = S (S (S S)), B = S (S S), P = A B, Q = B P, R = S P Q,
# R' = S Q (P Q); member n is (P Q)^n R vs (P Q)^n R' with (P Q)^(n+1) x = P Q ((P Q)^n x). ONE family-GF automaton
# (GF0.0 seeded with the members n = 0..3, generic watch of the n = 0 pair, P Q layers quotiented to one):
# * regeneration is byte-identical with the block on disk, and independent of PYTHONHASHSEED;
# * the emitted literal re-parses to an automaton passing TreeAut.lean's Boolean checks (closedS, reachClosed);
# * P Q has exactly one run; the side sets L1 / L2 contain the runs of R / R' and are closed under one P Q layer;
#   no pair of L1 x L2 is in reach (so every (P Q)^n R / (P Q)^m R' pair is separated);
# * direct runs separate members n = 0..12, and stage447_sep.check accepts the certificates for n = 0..6;
# * single-member completions: 14 + 8n states with no quotient, constant 22 with the one-layer quotient (n >= 1);
# * R43's (t, u) replays to the n = 3 member in 14 / 11 steps, and stage447_sep.check accepts autPQ on (t, u) through
#   those recorded steps.
import os
import subprocess
import sys

import pytest

import stage447_sep as P
import stage485_pqgen as G

HERE = os.path.dirname(os.path.abspath(__file__))


@pytest.fixture(scope='module')
def d():
    return G.build()


def test_terms_match_r44_definitions():
    assert G.R == P.parse('S (S (S (S S)) (S (S S))) (S (S S) (S (S (S S)) (S (S S))))')
    assert G.R2 == P.parse('S (S (S S) (S (S (S S)) (S (S S)))) '
                           '(S (S (S S)) (S (S S)) (S (S S) (S (S (S S)) (S (S S)))))')
    assert G.member(2, G.R) == ((G.PQ, (G.PQ, G.R)))


def test_block_on_disk_matches(d):
    assert G.block_on_disk() == G.emit(d)


def test_regeneration_hashseed_independent():
    outs = []
    for seed in ('0', '4242'):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        outs.append(subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage485_pqgen.py'), '--emit'],
                                   env=env, cwd=HERE, capture_output=True, text=True, check=True).stdout)
    assert outs[0] == outs[1] and G.BEGIN in outs[0]


def test_sizes(d):
    assert (d.n, len(d.trip), len(d.reach)) == (22, 136, 56)


def test_reparsed_block_passes_lean_checks(d):
    sv, T, R = G.reparse(G.emit(d))
    assert sv == d.sv == 0
    nconf, bad = G.closedS(sv, T)
    assert nconf > 0 and bad == 0
    assert G.reachClosed(sv, T, R) == 0


def test_layer_invariant(d):
    assert G.runs_set(d, G.PQ) == {d.pq}
    assert G.runs_set(d, G.R) <= set(d.L1) and G.runs_set(d, G.R2) <= set(d.L2)
    for L in (d.L1, d.L2):
        assert all(any(b == q and r in L for (b, r) in d.rows[d.pq]) for q in L)
    reach = set(d.reach)
    assert not any((a, b) in reach for a in d.L1 for b in d.L2)


def test_separates_members_directly(d):
    reach = set(d.reach)
    for n in range(0, 13):
        A, B = G.runs_set(d, G.member(n, G.R)), G.runs_set(d, G.member(n, G.R2))
        assert A and B and A <= set(d.L1) and B <= set(d.L2)
        assert not any((a, b) in reach for a in A for b in B)


def test_stage447_check_accepts(d):
    for n in range(0, 7):
        t, u = G.member(n, G.R), G.member(n, G.R2)
        q1, q2 = min(G.runs_set(d, t)), min(G.runs_set(d, u))
        cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, (), (), 'stage485', d.n)
        assert P.check(cert, t, u) is True, n


def test_control_rejected(d):
    t = G.member(2, G.R)
    q = min(G.runs_set(d, t))
    cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q, q, (), (), 'stage485', d.n)
    assert P.check(cert, t, t) is not True


def test_single_member_sizes():
    assert [G.plain_states(n) for n in range(6)] == [14 + 8 * n for n in range(6)]
    assert [G.quot_states(n) for n in range(1, 6)] == [22] * 5


def test_tu_replays_to_member_3(d):
    t, u = P.parse(G.TU_T), P.parse(G.TU_U)
    assert (P.size(t), P.size(u)) == (16, 17)
    assert (len(d.tu_t), len(d.tu_u)) == (14, 11)
    assert G.replay(d.tu_t, t) == G.member(3, G.R) and G.replay(d.tu_u, u) == G.member(3, G.R2)


def test_stage447_check_accepts_tu(d):
    t, u = P.parse(G.TU_T), P.parse(G.TU_U)
    lr = lambda ps: tuple(''.join('L' if b else 'R' for b in p) for p in ps)
    q1, q2 = min(G.runs_set(d, G.member(3, G.R))), min(G.runs_set(d, G.member(3, G.R2)))
    cert = P.Cert(d.sv, tuple(d.trip), tuple(d.reach), q1, q2, lr(d.tu_t), lr(d.tu_u), 'stage485', d.n)
    assert P.check(cert, t, u) is True
