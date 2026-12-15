# Stage 532 tests: Proposition PP (R69 §4.2–§4.3) pinned in TwinPPCerts*.lean. Data: the committed fixture
# probes/stage532_ppcert_fixture.json (5 Stage 530 automata + 35 Stage 531 automata; controls).
# Checked here: the fixture covers the 10 blocked members x P1-P4 exactly once, its Stage 530 part is the Stage 530
# fixture unchanged; every certificate passes (M), (C), (Y) and PP with R69 §4.4's table sizes; the fillers pass the
# side checks; the controls behave (H-accepted: root pair reached, a pure term in L(root); noy: (Y) fails; t1 / P3:
# passes); PP is live (the (y, y) seed puts the root pair back everywhere; dropping any pair of a small least table
# breaks the closure, so the emitted tables are least); the Lean files on disk are what the emitter writes,
# and every theorem of TwinPP*.lean is pinned in Audit.lean with axioms within {propext, Quot.sound}.
import os
import re

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage530_obstrcert as O
import stage532_ppcert as P

FX = P.load_fixture()
# R69 §4.4 / blk.jsonl: R sizes of the least tables
R_SIZE = {'b1': (39, 40, 29, 33), 'b2': (39, 40, 29, 33), 'b3': (39, 40, 29, 33), 'b4': (39, 40, 29, 33),
          'b5': (40, 40, 30, 34), 'b6': (41, 40, 40, 34), 'b7': (41, 44, 43, 37), 'b8': (114, 130, 75, 83),
          'b9': (856, 857, 856, 861), 'b10': (1640, 1652, 1651, 1654)}


def test_provenance_and_coverage():
    assert 'Stage 530' in FX['provenance'] and 'stage531' in FX['provenance']
    got = sorted((c['name'], c['pair']) for c in FX['certs'])
    assert got == sorted((nm, p) for nm, _ in P.MEMBERS for p in P.PAIRS)
    for c in FX['certs']:
        assert P.member_of(c['term']) == c['name']


def test_stage530_part_unchanged():
    old = {(c['name'], c['pair']): c for c in O.load_fixture()['certs']}
    assert len(old) == 5
    for c in FX['certs']:
        if (c['name'], c['pair']) in old:
            o = old[(c['name'], c['pair'])]
            assert c['trans'] == o['trans'] and c['root'] == o['root'] and c['source'].endswith(o['source'])


def test_certificates_pass():
    for c in FX['certs']:
        r = P.check(c)
        assert r['ok'], (c['name'], c['pair'])
        assert r['R_size'] == R_SIZE[c['name']][P.PAIRS.index(c['pair'])], (c['name'], c['pair'])
        assert r['rootroot_yy'], (c['name'], c['pair'])


def test_sides():
    for p in P.PAIRS:
        assert P.sides_ok(p)
    a = R5.parse(P.pairs()['P1'][0])
    assert not P.normal(((('S', a), a), a))


def test_controls():
    res = P.run_checks(FX)
    for c in FX['acc']:
        r = res['acc:' + c['term']]
        assert r['ok'] and r['rootroot'] and r['y_failures'] == 0 and r['closure_failures'] == 0
        t = P.pure_root_term(c)
        assert t is not None and 'y' not in R5.show(t)
        assert c['root'] in I.run_states(I.index(c['trans']), t)
    n = res['noy']
    assert n['ok'] and n['y_failures'] == n['y_matches'] == 10 and n['closure_failures'] == 0
    assert res['pos']['ok']


def _closed(c, R):
    G = P.groups(c)
    return all((q, q2) in R for a, a2 in R for b, q in G[a] for b2, q2 in G[a2] if (b, b2) in R)


def test_tables_are_least_and_live():
    for c in FX['certs'][:8]:
        R, rows, _ = P.least_table(c)
        assert _closed(c, R)
        t1, t2, _ = P.pairs()[c['pair']]
        out = I.index(c['trans'])
        seeds = {(0, 0)} | {(1, p) for p in I.run_states(out, R5.parse(t1))} | \
            {(p, 1) for p in I.run_states(out, R5.parse(t2))}
        for pr in R - seeds:
            assert not _closed(c, R - {pr}), (c['name'], c['pair'], pr)


def test_lean_files_match_emitter():
    for path, text in P.build(FX).items():
        assert open(path).read() == text, path


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    names = [('TwinPP', 'TwinPP.lean')] + [('TwinPPCerts', os.path.basename(f)) for f in [P.BASE] + [
        P.file_of(nm) for nm, _ in P.MEMBERS]]
    total = 0
    for ns, f in names:
        for m in re.findall(r'^theorem (\S+)', open(os.path.join(D.U, f)).read(), re.M):
            assert '#guard_msgs in #print axioms %s.%s\n' % (ns, m) in audit, (ns, m)
            total += 1
    assert total > 400
    for m in re.finditer(r"'(TwinPP\S*)' depends on axioms: \[([^\]]*)\]", audit):
        assert set(m.group(2).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
    assert 'sorry' not in audit.split('TwinPP', 1)[1]


def test_separation_theorems_emitted():
    text = ''.join(P.build(FX).values())
    for nm, _ in P.MEMBERS:
        for p in P.PAIRS:
            t1n, t2n, _ = P.PAIR_TWINS[p]
            assert 'theorem sep_%s_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s)' % (
                nm, p, nm, t1n, nm, t2n) in text
    assert 'native_decide' not in text and 'sorry' not in text
