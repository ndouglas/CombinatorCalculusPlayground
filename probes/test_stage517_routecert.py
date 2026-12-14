# Stage 517 tests: the flat route certificates emitted into TwinRouteCerts*.lean (the Python side of TwinRoute.lean).
# The population and filler samples match R61 §2.5; every emitted certificate passes the checker (own replay, own
# one-Y reading, y-endedness, extraction on fillings); mutated certificates fail; the Lean files on disk are exactly
# what the emitter writes (no drift between the decide-checked data and the Python selection).
import os
import stage517_routecert as R

GROUPS = R.select()


def test_population_counts():
    assert [len(R.population(n)) for n in (8, 9, 10)] == [1032, 3756, 13820]


def test_filler_samples():
    F = {sg: len(R.fillers(sg)) for sg in R.GOOD}
    assert F == {22: 4, 23: 6, 24: 6, 25: 5, 28: 1, 29: 4, 30: 5, 32: 1, 33: 1}


def test_group_sizes():
    assert {k: len(v) for k, v in GROUPS.items()} == {'hv8': 27, 'hv9': 288, 'hv10r': 45, 'pop': 540}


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
    # TwinRoute.kCtx_cert
    assert R.check(KT, 23, KSTEPS, KBETA) == 'ok'


def test_mutated_node_height_fails():
    assert R.check(KT, 23, KSTEPS, [('node', 2), ('nf',)]) != 'ok'


def test_mutated_step_fails():
    assert R.check(KT, 23, KSTEPS[:-1] + [[1, 1, 1]], KBETA) == 'bad_steps'


def test_dropped_step_fails():
    assert R.check(KT, 23, KSTEPS[:-1], KBETA) != 'ok'


def test_empty_certificate_on_s_ended_term_fails():
    assert R.check(KT, 23, [], []) == 'not_y_ended'


def test_mutation_of_every_nontrivial_certificate_fails():
    # appending an `sc` token to a certificate whose E is not `S c` must fail
    n = 0
    for sg, t, steps, beta in GROUPS['hv10r'] + GROUPS['pop']:
        D = R.replay(t, steps)
        E = R.extract(beta, D, R.st_y(sg), R.headOk_y(sg), True)
        if isinstance(E, tuple) and E[0] == 'S': continue
        assert R.check(t, sg, steps, beta + [('sc',)]) == 'extract_fail'
        n += 1
    assert n == 430


def test_lean_files_match_emitter():
    for path, text in R.files(GROUPS).items():
        assert os.path.exists(path), path
        assert open(path).read() == text, path
