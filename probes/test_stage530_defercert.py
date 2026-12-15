# Stage 530 tests: deferred Lemma E elimination separations pinned in TwinInvariantDeferCerts*.lean (R68 §1.1–§1.2).
# Data: the committed fixture probes/stage530_defercert_fixture.json (Stage 529's sepcerts.jsonl, provenance inside).
# Checked here: the 40 certificates pass (erasure, deferred appliedness, route ending in c 0) with the reported counts
# (R68 §1.2 table); the negative controls hold (no immediate elimination, final label free, route minus its last token);
# the checker is live (one round early, a different final, the final added to E); the hash-consed transcriptions agree
# with Stage 528's tuple transcriptions of dev / appliedGE / the reading on random terms; the Lean files on disk are
# exactly what the emitter writes, and every theorem in them is pinned in Audit.lean.
import os
import random
import re

import stage528_invcert as I
import stage530_defercert as D

FX = D.load_fixture()


def test_provenance():
    assert 'stage529' in FX['provenance'] and 'reviewer' in FX['provenance']


def test_shape():
    assert len(FX['sep']) == 40 and len(D.members(FX)) == 10
    assert D.members(FX)[0] == 't3' and FX['sep'][0]['t'] == I.load_fixture()['certs']['t3']['term']
    for nm in D.members(FX):
        es = [e for e in FX['sep'] if e['name'] == nm]
        assert [e['pair'] for e in es] == ['P1', 'P2', 'P3', 'P4']
        assert [e['round'] for e in es] == [8, 11, 11, 11]          # R68 §1.2
        assert all(e['n'] == 2 for e in es)


def test_certificates_pass():
    res = D.run_checks(FX)
    assert len(res) == 50 and all(r['ok'] for r in res.values())
    # R68 §1.2: (occurrences, |E|) per member
    want = {'t3': (49, 20), 'm1': (289, 115), 'm2': (43, 13), 'm5': (79, 24), 'm6': (8, 3)}
    for nm, (m, e) in want.items():
        assert (res[nm + '_P1']['m'], res[nm + '_P1']['E']) == (m, e), nm


def test_checker_is_live():
    S = D.Store()
    e = FX['sep'][0]
    d = D.instance(S, FX, e)
    v = S.subst2(d['x2'], d['L'])
    assert D.gk_cert_ok(S, d['sg'], 0, v, e['round'], e['beta'])
    assert not D.gk_cert_ok(S, d['sg'], 0, v, e['round'] - 1, e['beta'])      # one round early
    assert not D.gk_cert_ok(S, d['sg'], 1, v, e['round'], e['beta'])          # ends in c 0, not c 1
    # another non-eliminated label as the final: the route does not end in c 0
    Ls, m = S.label(d['u'])
    other = next(j for j in range(1, m + 1) if j not in d['E'] and j != e['final'])
    L2 = S.relabel(Ls, lambda j: 2 if j in d['E'] else (0 if j == other else 1))
    assert not D.gk_cert_ok(S, d['sg'], 0, S.subst2(d['x2'], L2), e['round'], e['beta'])
    # the final label added to E: appliedGE fails, at every round up to 6
    L3 = S.relabel(Ls, lambda j: 2 if (j in d['E'] or j == e['final']) else 1)
    assert not any(S.applied_ge1(2, S.devn(L3, n)) for n in range(7))
    # only the labels applied in the labelling itself: far fewer than E (deferral needed)
    assert len(S.applied_labels(Ls)) < len(d['E'])


def _gen(rnd, n, consts):
    if n == 1:
        r = rnd.random()
        return 'S' if r < 0.6 else rnd.choice(consts)
    k = rnd.randint(1, n - 1)
    return (_gen(rnd, k, consts), _gen(rnd, n - k, consts))


def _of(S, t):
    if t == 'S': return 0
    if isinstance(t, int): return S.c(t)
    return S.app(_of(S, t[0]), _of(S, t[1]))


def _to(S, v):
    if v == 0: return 'S'
    if v < 0: return S.cidx(v)
    return (_to(S, S.F[v]), _to(S, S.X[v]))


def test_transcriptions_agree_with_stage528():
    rnd = random.Random(530)
    S = D.Store()
    for _ in range(800):
        t = _gen(rnd, rnd.randint(1, 20), [0, 1, 2])
        u = _of(S, t)
        assert _to(S, S.dev(u)) == I.dev(t)
        assert _to(S, S.subst2(_of(S, ('S', 'S')), u)) == I.subst2(('S', 'S'), t)
        assert _to(S, S.erase(u)) == I.erase(t)
        for j in (0, 1, 2):
            assert S.applied_ge1(j, u) == I.applied_ge1(t, j)
        for sg in (22, 24, 34):
            R = D.Reader(S, sg); H = I.HReading(sg)
            for k in ('s1', 's2', 'sc', 'nf', 'na'):
                a = R.tok(k, u); b = H.tok(k, t)
                assert (a is None and b is None) or _to(S, a) == b
            assert R.spineC(u) == I.spineC(t)


def test_node_token():
    # `node j` (TwinRouteH.tokNodeH): the right-spine node of height j, if S-ended and anchored
    S = D.Store(); R = D.Reader(S, 24)
    t = _of(S, ('S', ('S', 'S')))
    assert R.tok('node1', t) == _of(S, ('S', 'S')) and R.tok('node2', t) == t and R.tok('node3', t) is None
    y = _of(S, ('S', ('S', 0)))
    assert R.tok('node1', y) is None                                       # constant-ended spine


def test_lean_files_match_emitter():
    for path, text in D.build(FX).items():
        assert open(path).read() == text, path


def test_every_theorem_pinned():
    audit = open(os.path.join(D.ROOT, 'CombinatorCalculusPlayground', 'Audit.lean')).read()
    names = ['TwinInvSep.sep_of_elim_defer', 'Stage530.t3_link']
    for path in D.build(FX):
        names += ['TwinInvDeferCerts.' + m for m in re.findall(r'^theorem (\S+)', open(path).read(), re.M)]
    assert len(names) == 2 + 10 * (6 + 4 * 4)
    for nm in names:
        assert '#guard_msgs in #print axioms %s\n' % nm in audit, nm
    for m in re.finditer(r"'(TwinInvDeferCerts\.\S+|TwinInvSep\.sep_of_elim_defer)' depends on axioms: \[([^\]]*)\]", audit):
        assert set(m.group(2).split(', ')) <= {'propext', 'Quot.sound'}, m.group(1)
