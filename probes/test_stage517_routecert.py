# Stage 517 tests: the flat route certificates emitted into TwinRouteCerts*.lean (the Python side of TwinRoute.lean).
# The population and filler samples match R61 §2.5; every emitted certificate passes the checker (own replay, own
# one-Y reading, y-endedness, extraction on fillings); the "new" groups are exactly the H-rejected pairs outside P*A
# (Lean-computed table, re-checked by the kernel per chunk); mutated certificates fail; the filling comparison is
# live (a filler outside ClsFH0 σ trips it); the Lean files on disk are exactly what the emitter writes.
import os, collections
import stage517_routecert as R

GROUPS = R.select()


def test_population_counts():
    assert [len(R.population(n)) for n in (8, 9, 10)] == [1032, 3756, 13820]


def test_filler_samples():
    F = {sg: len(R.fillers(sg)) for sg in R.GOOD}
    assert F == {22: 4, 23: 6, 24: 6, 25: 5, 28: 1, 29: 4, 30: 5, 32: 1, 33: 1}


def test_group_sizes():
    assert {k: len(v) for k, v in GROUPS.items()} == \
        {'hv8': 27, 'hv9': 288, 'hv10r': 45, 'new8': 1029, 'new9': 5495, 'new10': 26155}


def test_new_pairs_per_state():
    per = {n: collections.Counter(c[0] for c in GROUPS['new%d' % n]) for n in (8, 9, 10)}
    assert per[8] == {22: 115, 23: 112, 24: 115, 25: 114, 28: 115, 29: 115, 30: 115, 32: 115, 33: 113}
    assert per[9] == {22: 613, 23: 603, 24: 613, 25: 610, 28: 613, 29: 613, 30: 613, 32: 612, 33: 605}
    assert per[10] == {22: 2913, 23: 2885, 24: 2913, 25: 2903, 28: 2913, 29: 2913, 30: 2913, 32: 2910, 33: 2892}


def test_pastar_split_of_hv_groups():
    # hv2fix-only N = 8 / 9 pairs are all in P*A; the 45 hv10r pairs are all outside (and among new10)
    M = {n: dict(zip(R.population(n), R.pastar_masks()[n])) for n in (8, 9, 10)}
    inpa = lambda sg, t: (M[R.size(t)][t] >> R.GOOD.index(sg)) & 1 == 1
    assert all(inpa(c[0], c[1]) for c in GROUPS['hv8'] + GROUPS['hv9'])
    assert not any(inpa(c[0], c[1]) for c in GROUPS['hv10r'])
    new10 = {(c[0], c[1]) for c in GROUPS['new10']}
    assert all((c[0], c[1]) in new10 for c in GROUPS['hv10r'])


def test_every_good_state_has_certificates():
    for name, certs in GROUPS.items():
        assert {c[0] for c in certs} == set(R.GOOD), name


def test_hv10r_all_reduce_and_use_node():
    for sg, t, steps, beta in GROUPS['hv10r']:
        assert steps and any(k[0] == 'node' for k in beta)


def test_all_certificates_pass():
    bad = [(name, sg, R.show(t), r) for name, certs in GROUPS.items() for sg, t, steps, beta in certs
           for r in [R.check(t, sg, steps, beta)] if r != 'ok']
    assert bad == []


KT = R.parse('S (S S) S (S S) (S S y) S')
KSTEPS = [[0, 0], [0, 0], [0], [0], [0], []]
KBETA = [('node', 1), ('nf',)]


def test_kappa_context_certificate():
    # TwinRoute.kCtx_cert; the two negative `example`s of TwinRoute.lean below
    assert R.check(KT, 23, KSTEPS, KBETA) == 'ok'
    assert R.check(KT, 23, KSTEPS, [('node', 2), ('nf',)]) != 'ok'
    assert R.check(KT, 23, KSTEPS[:-1], KBETA) != 'ok'


def test_mutated_step_fails():
    assert R.check(KT, 23, KSTEPS[:-1] + [[1, 1, 1]], KBETA) == 'bad_steps'


def test_empty_certificate_on_s_ended_term_fails():
    assert R.check(KT, 23, [], []) == 'not_y_ended'


SWAP = {'s1': 's2', 's2': 's1', 'nf': 'na', 'na': 'nf', 'sc': 's2'}


def mutants(steps, beta):
    """node heights ±1, last token dropped, token kinds swapped, last step dropped, a step's last bit flipped."""
    for i, k in enumerate(beta):
        if k[0] == 'node':
            for j in (k[1] - 1, k[1] + 1):
                yield 'node', steps, beta[:i] + [('node', j)] + beta[i + 1:]
        else:
            yield 'swap', steps, beta[:i] + [(SWAP[k[0]],)] + beta[i + 1:]
    if beta: yield 'droptok', steps, beta[:-1]
    if steps:
        yield 'dropstep', steps[:-1], beta
        for i, q in enumerate(steps):
            if q: yield 'flip', steps[:i] + [q[:-1] + [1 - q[-1]]] + steps[i + 1:], beta


def test_mutants_rejected_or_valid_never_fill_mismatch():
    # Every mutant is either rejected by the one-Y reading / replay, or is itself a valid certificate; by Lemma C
    # (`TwinRoute.tokG_fill`) a certificate accepted by the one-Y reading can never fail on a ClsFH0 filling, so
    # 'fill_mismatch' must not occur. The rejection counts are pinned.
    res = collections.Counter()
    for sg, t, steps, beta in GROUPS['hv10r'] + GROUPS['new8']:
        for kind, s2, b2 in mutants(steps, beta):
            r = R.check(t, sg, s2, b2)
            res[(kind, r == 'ok')] += 1
            assert r != 'fill_mismatch'
    rejected = sum(v for (k, ok), v in res.items() if not ok)
    assert res[('dropstep', True)] == 0 and res[('flip', True)] == 0
    assert rejected == REJECTED, dict(res)


REJECTED = 9560


def test_fill_comparison_is_live():
    # a filler outside ClsFH0 σ (here S, state 0) makes the filling comparison fail on certificates using nf / na
    hit = 0
    for sg, t, steps, beta in GROUPS['new8']:
        if any(k[0] in ('nf', 'na') for k in beta):
            assert R.check(t, sg, steps, beta, taus=['S']) == 'fill_mismatch'
            hit += 1
    assert hit > 0


def test_lean_files_match_emitter():
    for path, text in R.files(GROUPS).items():
        assert os.path.exists(path), path
        assert open(path).read() == text, path
