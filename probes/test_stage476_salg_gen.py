# Stage 476 tests: the generator of SAlg Lean files (probes/stage476_salg_gen.py).
#
# * packing one Nat per row round-trips (BEKW table, W = 6) and matches `SAlg.ofRows` decoding (shift, mod 2^W);
# * the Python model check accepts BEKW and a tiny 3-state algebra, and rejects a corrupted table;
# * the emitted text is deterministic (twice in-process, and across PYTHONHASHSEED in a subprocess), has one chunk
#   range theorem per row chunk, cell-chunk theorems per row glued into rows, the assembly chain and `sep`;
#   `--only` emits only the chosen row chunk(s); synchronous elaboration (flat kernel memory across theorems);
# * Lean (`lake env lean`, < 60 s, < 1.5 GB each): the emitted tiny algebra (chunk size 1) compiles with `check` and
#   `sep` on axioms ⊆ [propext, Quot.sound]; the emitted BEKW algebra compiles and decodes to `HnfAut.d` on all
#   35² state pairs.
import os
import pickle
import subprocess
import sys

import pytest

import stage468_hnfaut as H
import stage476_salg_gen as G

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
TINY = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]           # S in state 2: S S -> 1, S (S S) -> 0
TINY_S = 2


def test_width():
    assert [G.width(n) for n in (1, 2, 3, 35, 329, 512, 513)] == [1, 1, 2, 6, 9, 9, 10]


def test_pack_roundtrip_bekw():
    W = G.width(H.N)
    rows = G.pack(H.TAB, W)
    assert G.unpack(rows, H.N, W) == H.TAB
    assert all((rows[a] >> (W * b)) % (2 ** W) == H.TAB[a][b] for a in range(H.N) for b in range(H.N))


def test_model_check():
    assert G.model_failures(H.TAB, 0) == []
    assert G.model_failures(TINY, TINY_S) == []
    bad = [r[:] for r in H.TAB]
    bad[5][7] = 11
    assert G.model_failures(bad, 0) != []
    assert G.model_failures([[0, 3], [0, 0]], 0) == [('row', 0)]


def test_pick_pair():
    assert G.pick_pair(TINY, TINY_S, [('S S', 'S S'), ('S (S S)', 'S S'), ('S', 'S S')]) == ('S', 'S S')
    assert G.pick_pair(TINY, TINY_S, [('S S', 'S S')]) is None


def test_emit_shape_and_determinism():
    a = G.emit(H.TAB, 0, 'B', chunk=8, cells=10, pair=('S', 'S S'))
    assert a == G.emit(H.TAB, 0, 'B', chunk=8, cells=10, pair=('S', 'S S'))
    lines = a.splitlines()
    assert [ln.split()[1] for ln in lines if ln.startswith('theorem rows_')] == \
        ['rows_0', 'rows_8', 'rows_16', 'rows_24', 'rows_32']
    assert sum(ln.startswith('theorem ranges_') for ln in lines) == 5
    assert sum(ln.startswith('theorem row_') for ln in lines) == 35
    assert sum(ln.startswith('theorem cells_') for ln in lines) == 35 * 4
    assert 'theorem cells_7_30 : A.checkCells 7 30 35 = true := by decide +kernel' in lines
    assert 'theorem row_7 : A.checkRows 7 8 = true := SAlg.checkRows_one (SAlg.checkCells_trans (SAlg.checkCells_trans ' \
           '(SAlg.checkCells_trans cells_7_0 cells_7_10) cells_7_20) cells_7_30)' in lines
    assert 'theorem rows_32 : A.checkRows 32 35 = true := (SAlg.checkRows_trans (SAlg.checkRows_trans row_32 row_33) ' \
           'row_34)' in lines
    assert '    (SAlg.checkRows_trans (SAlg.checkRows_trans (SAlg.checkRows_trans (SAlg.checkRows_trans rows_0 rows_8) ' \
           'rows_16) rows_24) rows_32)' in lines
    assert 'set_option Elab.async false' in lines
    assert 'theorem sep : ¬ Joinable t u :=' in a and 'theorem u_val : A.val u = 1 := by decide +kernel' in a
    assert '#print axioms' not in a
    assert G.emit(H.TAB, 0, 'B', cells=10, pair=('S', 'S S'), axioms=True).endswith(
        'end B\n\n#print axioms B.check\n#print axioms B.sep\n')
    b = G.emit(H.TAB, 0, 'B', chunk=8, cells=10, only=[16], pair=('S', 'S S'))
    assert [ln for ln in b.splitlines() if ln.startswith('theorem rows_')] == \
        ['theorem rows_16 : A.checkRows 16 24 = true := ' + G.chain(['row_%d' % x for x in range(16, 24)],
                                                                    'SAlg.checkRows_trans')]
    assert 'theorem check' not in b and 'theorem sep' not in b and 'theorem t_val' in b


def test_default_cells():
    assert [G.default_cells(n) for n in (3, 35, 329, 723, 20000)] == [4333, 371, 39, 17, 1]


def test_cli_hashseed_independent(tmp_path):
    mp = tmp_path / 'tiny.pkl'
    pickle.dump({'T': TINY, 's': TINY_S}, open(mp, 'wb'))
    outs = []
    for seed in ('0', '4242'):
        op = tmp_path / ('out%s.lean' % seed)
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONDONTWRITEBYTECODE='1')
        subprocess.run([sys.executable, '-B', os.path.join(HERE, 'stage476_salg_gen.py'), str(mp), str(op),
                        '--name', 'Tiny', '--chunk', '1', '--pair', 'S S', 'S (S S)', '--check'],
                       env=env, cwd=HERE, capture_output=True, text=True, check=True)
        outs.append(op.read_text())
    assert outs[0] == outs[1]


def lean(path):
    r = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout + r.stderr


def test_lean_tiny(tmp_path):
    text = G.emit(TINY, TINY_S, 'Tiny', chunk=1, pair=('S S', 'S (S S)'))
    p = tmp_path / 'Tiny.lean'
    p.write_text(text + '#print axioms Tiny.sep\n')
    code, out = lean(p)
    assert code == 0, out
    assert "'Tiny.sep' depends on axioms: [propext, Quot.sound]" in out
    assert 'sorry' not in out and 'error' not in out


def test_lean_bekw_roundtrip(tmp_path):
    text = G.emit(H.TAB, 0, 'BekwGen', chunk=7, pair=('S (S S S) S (S S S)', 'S'))
    text += ('\nexample : (List.range 35).all (fun a => (List.range 35).all fun b => '
             'Nat.beq (BekwGen.A.d a b) (HnfAut.d a b)) = true := by decide +kernel\n'
             '#print axioms BekwGen.sep\n')
    p = tmp_path / 'BekwGen.lean'
    p.write_text(text)
    code, out = lean(p)
    assert code == 0, out
    assert "'BekwGen.sep' depends on axioms: [propext, Quot.sound]" in out
    assert 'sorry' not in out and 'error' not in out, out
