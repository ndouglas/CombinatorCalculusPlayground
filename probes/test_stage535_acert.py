# Stage 535 tests: product-free PP certificates (R71 Lemma M + Proposition A) pinned in TwinPPACerts*.lean. Data: the
# committed fixture probes/stage535_acert_fixture.json (the pinned subset of the 647 Stage 534 PP certificates; the
# H-accepted control).
# Checked here: the fixture holds the 28 never-examined instances and distinct (term, pair) keys in priority order; every
# certificate passes (M), (C), (Y), the M-labelling (root value = the term's rejecting M value), (A1) or (A2), the root
# is not pure, the sides pass; the table encoding read the Lean way (`rget`, `rowPairs`) is the automaton; the controls
# behave (A violated, no M-labelling, H-accepted with a pure root); mutations are rejected; the Lean files on disk are
# what the emitter writes; every theorem of TwinPPA.lean / TwinPPACerts*.lean is pinned in Audit.lean with axioms
# within {propext, Quot.sound}.
import os
import re

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A

FX = A.load_fixture()
CERTS = [A.unflat(e) for e in FX['certs']]


def test_provenance_and_priority():
    assert 'Stage 534' in FX['provenance'] and 'priority' in FX['provenance']
    keys = [(R5.parse(c['term']), c['pair']) for c in CERTS]
    assert len(keys) == len(set(keys))
    cls = [c['class'] for c in CERTS]
    assert cls.count('never28') == 28
    assert cls == sorted(cls, key=['never28', 'all4', 'omega'].index)
    om = [len(c['trans']) for c in CERTS if c['class'] == 'omega']
    assert om == sorted(om)
    for c in CERTS:
        assert c['pair'] in A.PAIRS and c['source'].startswith('stage534/lefford_out/')
        assert c['matches'] == sum(A.closure_work(c, A.table(c)[2]))


def test_certificates_pass():
    for c in CERTS:
        r = A.check(c)
        assert r['ok'], (c['name'], c['pair'], r)
        assert r['root_mv'] == r['mv_term'] and not A.macc(r['root_mv'])


def _rget(chs, b):
    """`TwinPPA.rget` (chunks of 16, one comparison per skipped chunk)."""
    for ch in chs:
        if b < 16: return ch[b] if b < len(ch) else []
        b -= 16
    return []


def _row_pairs(chs):
    """`TwinPPA.rowPairs 0`."""
    out = []
    for k, ch in enumerate(chs):
        for j, qs in enumerate(ch):
            out += [(16 * k + j, q) for q in qs]
    return out


def _chunks(row):
    out = []
    for k in range(0, len(row), 16):
        ch = row[k:k + 16]
        while ch and not ch[-1]: ch = ch[:-1]
        out.append(ch)
    return out


def test_table_encoding_read_as_in_lean():
    for c in CERTS[:60] + CERTS[-20:]:
        rows, O, T = A.table(c)
        n = c['nstates']
        for a in range(n):
            chs = _chunks(rows[a])
            assert all(len(ch) <= 16 for ch in chs)
            assert _row_pairs(chs) == O[a]
            for b in range(n):
                assert _rget(chs, b) == T.get((a, b), [])
            assert all(b < n and q < n for b, q in O[a])


def test_mlabel_is_forced_and_lemma_m():
    for c in CERTS[:40]:
        mu = A.mlabel(c)
        assert mu[0] == 0 and mu[1] == 1
        for a, b, q in c['trans']:
            assert mu[q] == A.md(mu[a], mu[b])
        # Lemma M: every pure state has an accepting M value, so the rejecting root is not pure
        for q in A.pure_states(c):
            assert A.macc(mu[q])


def test_controls():
    res = A.run_checks(dict(FX, certs=FX['certs'][:1]), full=True)
    assert res['ctlA']['ok'] and res['ctlM']['ok']
    acc = [k for k in res if k.startswith('acc:')]
    assert len(acc) == 1 and res[acc[0]]['ok']
    r = res[acc[0]]
    assert r['root_pure'] and A.macc(r['mv_term']) and r['mlabel'] and r['A1'] and r['A2']


def test_mutations_rejected():
    c = CERTS[0]
    argbad, mbad, _ = A.mutants(c)
    assert not A.check(argbad)['ok'] and not A.check(mbad)['ok']
    # a pure term into the root (one added transition) is rejected: the root is pure and the labelling breaks
    r = A.check(dict(c, trans=c['trans'] + [[0, 0, c['root']]]))
    assert not r['ok'] and r['root_pure'] and not r['mlabel']
    # a dropped transition on the run of the term breaks (M) or the closure / y-rule somewhere
    broken = 0
    for i in range(len(c['trans'])):
        r = A.check(dict(c, trans=c['trans'][:i] + c['trans'][i + 1:]))
        broken += not r['ok']
    assert broken > 0
    # changing the pair or the term breaks the certificate
    other = {'P1': 'P2', 'P2': 'P1', 'P3': 'P1', 'P4': 'P1'}[c['pair']]
    assert not A.check(dict(c, pair=other))['ok']


def test_lean_files_match_emitter():
    out = A.build(FX)
    assert len(out) == len(A.parts(FX)) + 1
    for path, text in out.items():
        assert open(path).read() == text, path
    on_disk = sorted(f for f in os.listdir(D.U) if re.fullmatch(r'TwinPPACerts\d*\.lean', f))
    assert on_disk == sorted(os.path.basename(p) for p in out)


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    root = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground.lean')).read()
    files = [('TwinPPA', 'TwinPPA.lean')] + [('TwinPPACerts', os.path.basename(p)) for p in A.build(FX)]
    total = 0
    for ns, f in files:
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in audit
        assert 'import CombinatorCalculusPlayground.Universality.%s\n' % f[:-5] in root
        for m in re.findall(r'^theorem (\S+)', open(os.path.join(D.U, f)).read(), re.M):
            assert '#guard_msgs in #print axioms %s.%s\n' % (ns, m) in audit, (ns, m)
            total += 1
    assert total > 12 * len(CERTS)
    for m in re.finditer(r"'(TwinPPA\S*)' depends on axioms: \[([^\]]*)\]", audit):
        assert set(m.group(2).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)


def test_separation_theorems_emitted():
    text = ''.join(A.build(FX).values())
    for c in CERTS:
        t1n, t2n = A.PAIR_TWINS[c['pair']]
        assert 'theorem sep_%s_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s)' % (
            c['name'], c['pair'], c['name'], t1n, c['name'], t2n) in text
    assert 'native_decide' not in text and 'sorry' not in text and 'Classical' not in text
    lean = open(os.path.join(D.U, 'TwinPPA.lean')).read()
    assert 'native_decide' not in lean and 'sorry' not in lean
