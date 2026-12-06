# Stage 452: a (0, K) fast lane for DESC-GF (docs/superpowers/specs/2026-12-06-kfast-design.md, Goal 2).
#
# Why: Q19 (docs/rta97-q19-recon-2026-12-06.md) found that engine-state pairs (saw2E y at two states of one stream,
# non-convertible by Theorem S', Sawtooth2.saw2_no_recurrence) separate by a PURE-TRUNCATION GF-root rung (0, K),
# K = 4..6, in seconds, while stage450_gf.ladder() reaches (0, 6) only as rung 27 (dovetail round >= 11) behind the
# expensive (h, 0) rungs. The obstruction is DESC-GF's schedule, not its abstraction. This module changes the schedule
# only; stage450_gf.desc_gf / desc_gf_dovetail and stage451_join.desc_gf_join_dovetail are imported unmodified.
#
# * The fast pass of round B, `fast_pass(t, u, B, done)`: GF on the ORIGINAL pair at the single rungs (0, K),
#   K = 0, 1, ..., fast_K(B), with the generic watch rule (stage450_gf.watch) and the caps fast_bounds(B); the first
#   separation wins. `done` (a set, carried across rounds by the dovetails) holds the K whose completion FINISHED
#   without separating (same state or merged): a finished completion does not depend on the caps, so it is never
#   re-run. A rung stopped by a cap is retried in later rounds with larger caps.
#     fast_K(B)      = 4 + 2B                                      (6, 8, 10, ...)
#     fast_bounds(B) = stage450_gf.Bounds with gf_max_states  = 20,000 * 2^(B-1),
#                                              gf_max_trans   = 200,000 * 2^(B-1),
#                                              gf_max_configs = 500,000 * 2^(B-1)
#   (Q19's stress case y29 (2,2) vs (1,2) needs (0, 6): 11,494 states, 60,799 transitions, 91,642 configurations.)
#   Every bound strictly increases with B. No verdict depends on time.
# * `desc_gf_fast(t, u, B, done=None)`: the fast pass of round B, then (if it did not separate) exactly
#   stage450_gf.desc_gf(t, u, stage450_gf.bounds_for(B)). A fast separation is returned as a Stage 449 certificate
#   (stage449_desc.Cert, empty path, leaf kind 'GF-root', level 'GF0.K'), re-checked on the original pair by
#   stage447_sep.check before it is returned (stats phase 'GF-fast', fast_K, states). Otherwise the verdict is
#   desc_gf's, with stats['fast'] added; an undecided verdict also names the fast pass's bounds: 'fast_K' (no rung
#   <= fast_K(B) separated) and 'fast_caps' (some rung stopped by a cap).
#   CONTAINMENT: round B of the fast dovetail separates whenever round B of desc_gf_dovetail does (the fast pass can
#   only add separations before it; every separation is certificate-checked, so it is sound regardless).
# * `desc_gf_fast_dovetail(t, u, max_round=None)`: desc_gf_fast for B = 1, 2, ...; `desc_gf_join_fast_dovetail`: per
#   round the Stage 451 joiner at stage451_join.bounds_for(B) first (a replayed witness -> 'convertible', phase
#   'JOIN'), then desc_gf_fast. The first 'separated' / 'convertible' wins (round in stats['round']); a finite
#   max_round gives undecided(<last round's bounds hit>, max_round).
# * Task 3 (spec Goal 4): `lift_arg` with a GF function part. stage449_desc.lift_arg lifts a separation of the
#   arguments c, d of head-divergent E c, F d with the level-0 G0 automaton of (E, F) as the function part; that is
#   sound only if the function part's over-approximation of the reducts of E, F has no S x y form (an S-configuration
#   sv.x -> p, p.y -> qE), and Q19 found G0 has one on every F-engine head (the H1 hole). `lift_arg_gf` takes the
#   function part from the GF completion gf_complete(E, F, h, K, W = ()) instead (stage450_gf; origin names plus the
#   depth-K truncation, still closed under S-rewriting). `admits_sxy` is a sufficient rejection heuristic, not an
#   exact criterion: an S x y form in the function part breaks closure of the lifted automaton unless a coincidental
#   transition into Q1 repairs it, and stage447_sep.check alone gates soundness. The descent searches `_G0Lift` /
#   `_GFLift` (stage449_desc._Search / stage450_gf._GFSearch with lift_arg overridden) keep the DEFAULT lift
#   wherever G0 has no S x y form (so whatever the default accepts is reproduced exactly) and otherwise try the
#   rungs (0, K), K = 1 .. fn_K; the first without an S x y form wins (level suffix '^argGF0.K'). The lifted
#   certificate is still accepted only if stage447_sep.check passes at that node, and again on the original pair at
#   the root. The rung chosen for (E, F) is memoised; if its lift then fails `check`, higher rungs are NOT retried
#   for that pair.
#   Recheck resources: a LiftCert may name h, K <= FN_MAX = fast_K(LIFT_MAX_ROUND) = 12, and LiftCert.root rebuilds
#   each GF function part under the finite caps RECHECK_BOUNDS = stage450_gf.bounds_for(LIFT_MAX_ROUND) (a cap ->
#   recheck False). So the lift phases accept fn_K <= FN_MAX and GF caps <= RECHECK_BOUNDS only (lift='gf' is
#   supported for rounds B <= LIFT_MAX_ROUND = 4; ValueError beyond).
#     `desc_g0_lift(t, u, bounds, fn_K)`: desc_g0, then (only if it is undecided with a rejected lift) phase 'G0L'.
#     `desc_gf_lift(t, u, bounds, fn_K)`: stage450_gf.desc_gf, then (only if it is undecided with a rejected lift)
#       phase 'G0L' (the G0 descent with the GF lift), then phase 'GFL' (the GF descent with the GF lift). A decided
#       desc_gf / desc_g0 verdict is returned unchanged, so these contain the defaults verbatim.
#     `desc_gf_fast(..., lift='gf')` and the dovetails' `lift='gf'` use desc_gf_lift(bounds_for(B), fast_K(B)) in place
#       of desc_gf (after the fast pass, as before); the default lift='g0' is the unchanged Task 1 code path.
#   Certificates: a separation that used a GF function part is a `LiftCert` (format 'stage452-desc-lift/1'): Stage
#   449's JSON with 'fn': [h, K] on each such 'app' comp-1 layer; `recheck` rebuilds it (the GF completion is
#   deterministic) and calls stage447_sep.check; any other certificate goes to stage449_desc.recheck unchanged (which
#   refuses the new format). Undecided verdicts of the lift phases add 'lift_fn' (no rung <= fn_K excludes S x y)
#   and 'lift_caps' (a function-part completion hit the GF caps).
# * CLI (from probes/):
#     run SET OUT R [--start N --count N] [--join] [--lift gf]
#                                                    desc_gf_(join_)fast_dovetail(t, u, R) on rows of SET (a
#                                                    stage447_sep set file); JSONL {set, i, label, verdict, round,
#                                                    phase, fast_K, states, leaf_level, checked, sec} (+ lift,
#                                                    root_level with --lift gf)
#     summ OUT...                                    tallies by family / verdict / round / phase / K
#
# Memory: single process, one GF completion at a time (<= gf_max_trans transitions); run under
# memguard.sh 3000 timeout 900. Q19 measured the y29 rows at < 400 MB through round 1.
import json
import math
import re
import sys
import time
from collections import Counter

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage451_join as J

FAST_BOUND_NAMES = ('fast_K', 'fast_caps')
LIFT_BOUND_NAMES = ('lift_fn', 'lift_caps')
BOUND_NAMES = (tuple(x for x in G.BOUND_NAMES if x != 'max_round') + FAST_BOUND_NAMES + LIFT_BOUND_NAMES +
               ('max_round',))
LIFT_FORMAT = 'stage452-desc-lift/1'
LIFTS = ('g0', 'gf')


def fast_K(B):
    """the largest truncation depth K of round B's fast pass"""
    return 4 + 2 * B


def fast_bounds(B):
    """round B's caps per fast-pass completion (the DESC fields are unused by the fast pass)"""
    g = 2 ** (B - 1)
    return G.Bounds(gf_rungs=1, gf_max_states=20000 * g, gf_max_trans=200_000 * g, gf_max_configs=500_000 * g)


def fast_pass(t, u, B, done=None):
    """GF-root at (0, K), K = 0 .. fast_K(B), skipping K in `done`; a stage450_gf.GFResult whose stats carry 'tries'
    [K, outcome, states] and the separating K. Adds to `done` every K whose completion finished without separating."""
    done = set() if done is None else done
    b = fast_bounds(B)
    W = G.watch(t, u)
    stats = {'tries': []}
    hit = set()
    if t == u:
        return G.GFResult('undecided', (), None, stats)
    for K in range(fast_K(B) + 1):
        if K in done:
            continue
        g = G.gf_separate(t, u, W, b, [(0, K)])
        if g.verdict == 'separated':
            if not P.check(g.cert, t, u):
                raise AssertionError('fast pass: certificate rejected by stage447_sep.check at (0, %d)' % K)
            stats['tries'].append([K, 'SEP', g.cert.nstates])
            stats.update(K=K, states=g.cert.nstates)
            return G.GFResult('separated', (), g.cert, stats)
        why = g.stats['tries'][-1][1]
        stats['tries'].append([K, why])
        if why in ('same-state', 'merged'):
            done.add(K)
        else:
            hit.add('fast_caps')
    hit.add('fast_K')
    return G.GFResult('undecided', tuple(x for x in FAST_BOUND_NAMES if x in hit), None, stats)


def desc_gf_fast(t, u, B, done=None, lift='g0'):
    """round B: the fast pass, then stage450_gf.desc_gf(t, u, stage450_gf.bounds_for(B)) (lift='g0', the default) or
    desc_gf_lift(t, u, stage450_gf.bounds_for(B), fast_K(B)) (lift='gf'); a stage449_desc.Result"""
    if lift not in LIFTS:
        raise ValueError('lift must be one of %r, not %r' % (LIFTS, lift))
    if lift == 'gf' and B > LIFT_MAX_ROUND:
        raise ValueError('lift=\'gf\' is supported for rounds B <= %d (recheck limits)' % LIFT_MAX_ROUND)
    g = fast_pass(t, u, B, done)
    fast = {'B': B, 'K_max': fast_K(B), 'tries': g.stats['tries']}
    if g.verdict == 'separated':
        cert = D.Cert(P.show(t), P.show(u), 'separated', (), D._leaf_record(g.cert, 'GF-root', 0), None)
        stats = {'phase': 'GF-fast', 'fast_K': g.stats['K'], 'fast': fast, 'nodes': 0, 'passes': 0, 'gf_runs': 0}
        return G._sep_result(cert, t, u, g.cert, stats)            # re-checks the root certificate on (t, u)
    if lift == 'g0':
        r = G.desc_gf(t, u, G.bounds_for(B))
    else:
        r = desc_gf_lift(t, u, G.bounds_for(B), fast_K(B))
    r.stats['fast'] = fast
    if r.verdict == 'undecided':
        hit = set(r.bounds_hit) | set(g.bounds_hit)
        return D.Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, r.stats)
    return r


def _undecided(r, B):
    hit = set(r.bounds_hit) | {'max_round'}
    return D.Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, dict(r.stats, round=B))


def desc_gf_fast_dovetail(t, u, max_round=None, lift='g0'):
    """desc_gf_fast(t, u, B, lift=lift) for B = 1, 2, ...: the first 'separated' / 'convertible' (round in
    stats['round'])"""
    r = D.Result('undecided', (), None, {'round': 0})
    done = set()
    B = 0
    while max_round is None or B < max_round:
        B += 1
        r = desc_gf_fast(t, u, B, done, lift)
        r.stats['round'] = B
        if r.verdict in ('separated', 'convertible'):
            return r
    return _undecided(r, B)


def desc_gf_join_fast_dovetail(t, u, max_round=None, lift='g0'):
    """per round B: the Stage 451 joiner at stage451_join.bounds_for(B) (a replayed witness -> 'convertible'), then
    desc_gf_fast(t, u, B, lift=lift); the first 'separated' / 'convertible' (round in stats['round'])"""
    r = D.Result('undecided', (), None, {'round': 0})
    done = set()
    B = 0
    while max_round is None or B < max_round:
        B += 1
        w, why = J.join_detail(t, u, J.bounds_for(B))
        if w is not None:
            cert = D.Cert(w.t, w.u, 'convertible', witness=(w.steps_t, w.steps_u))
            if not D.recheck(cert.to_json(), t, u):
                raise AssertionError('joiner witness rejected by stage449_desc.recheck')
            return D.Result('convertible', (), cert, {'phase': 'JOIN', 'round': B, 'join_rule': w.rule,
                                                      'join': why})
        r = desc_gf_fast(t, u, B, done, lift)
        r.stats['round'] = B
        r.stats['join'] = why
        if r.verdict in ('separated', 'convertible'):
            return r
    return _undecided(r, B)


# --- Task 3: lift_arg with a GF function part -------------------------------------------------------------------------
_UNCAPPED = G.Bounds(gf_max_states=10**9, gf_max_trans=10**9, gf_max_configs=10**12)
LIFT_MAX_ROUND = 4                                      # lift='gf' rounds whose certificates recheck can rebuild
FN_MAX = 4 + 2 * LIFT_MAX_ROUND                         # = fast_K(LIFT_MAX_ROUND): largest h or K a LiftCert may name
RECHECK_BOUNDS = G.bounds_for(LIFT_MAX_ROUND)           # GF caps for rebuilding a function part (a cap -> False)
_GF_CAPS = ('gf_max_states', 'gf_max_trans', 'gf_max_configs')


def fn_rungs(fn_K):
    """the function-part rungs tried after G0, in order: (0, K), K = 1 .. fn_K (pure truncation, no watched NFs)"""
    return tuple((0, K) for K in range(1, fn_K + 1))


def admits_sxy(C, sv, qs):
    """True iff the completion C has transitions sv.x -> p and p.y -> q with q in qs: then q's language (an
    over-approximation of the reducts) has an S x y form, and the argument lift built on q is in general not closed
    under S-rewriting (the configuration sv.x -> p, p.y -> q, q.c -> Q1 needs a reduct transition into Q1, which the
    lift adds only coincidentally). A sufficient rejection heuristic, not an exact criterion: stage447_sep.check
    decides validity."""
    qs = set(qs)
    for (a, _), ps in C.D.items():
        if a != sv:
            continue
        for p in ps:
            for (_, r) in C.F.get(p, ()):
                if r in qs:
                    return True
    return False


def _lift_with(cert, C, sv, qE, qF, steps_t, steps_u, suffix):
    """stage449_desc.lift_arg's construction over the given function-part completion C (states for E, F: qE, qF)"""
    n0 = len(C.V)

    def m(s):
        return sv if s == cert.sv else n0 + s
    trans = [(a, b, r) for (a, b), rs in C.D.items() for r in rs]
    trans += [(m(a), m(b), m(r)) for (a, b, r) in cert.trans]
    n = n0 + cert.nstates
    Q1, Q2 = n, n + 1
    n += 2
    trans += [(qE, m(cert.q1), Q1), (qF, m(cert.q2), Q2)]
    C2 = P._Completion(10**9, 10**9, 10**9, math.inf)
    for (a, b, r) in trans:
        C2.add(a, b, r)
    return P.Cert(sv, tuple(sorted(set(trans))), tuple(sorted(C2.common_pairs(sv))), Q1, Q2,
                  tuple(steps_t) + tuple('R' + p for p in cert.steps_t),
                  tuple(steps_u) + tuple('R' + p for p in cert.steps_u), cert.level + suffix, n)


def lift_arg_gf(cert, E1, E2, steps_t, steps_u, h, K, bounds=None):
    """stage449_desc.lift_arg with the function part GF(h, K, W = ()) of (E1, E2) in place of G0 (level suffix
    '^argGF<h>.<K>'). Sound when E1, E2 are head-divergent and admits_sxy is False -- `check` decides validity.
    bounds: the GF caps (a stage450_gf.Bounds; None = uncapped); raises stage447_sep.Cap at them."""
    C, sv, qE, qF = G.gf_complete(E1, E2, h, K, (), bounds or _UNCAPPED)
    return _lift_with(cert, C, sv, qE, qF, steps_t, steps_u, '^argGF%d.%d' % (h, K))


class _LiftMixin:
    """lift_arg override for a descent search: the DEFAULT (stage449_desc.lift_arg, G0) wherever G0's function part
    has no S x y form or its completion is capped (the default then reports the cap), else the first rung of
    fn_rungs(fn_K) whose GF function part has none (admits_sxy, a heuristic; check decides). The choice is memoised
    per (E, F) (a pure function of the terms and the caps); a chosen rung whose lift then fails `check` is not
    retried with a higher rung. The bounds it hit are re-reported on every use, since the hit set is per pass."""

    def _setup_lift(self, fn_K, fn_bounds):
        self.fn_K, self.fn_bounds = fn_K, fn_bounds
        self.fn_memo = {}
        self.gf_lifts = 0

    def _choose(self, E1, E2):
        try:
            C, sv, q1, q2 = P._g_complete(E1, E2, 0, self.bud)
        except P.Cap:
            return None, ()
        if not admits_sxy(C, sv, (q1, q2)):
            return None, ()
        hit = set()
        for (h, K) in fn_rungs(self.fn_K):
            try:
                C, sv, q1, q2 = G.gf_complete(E1, E2, h, K, (), self.fn_bounds)
            except P.Cap:
                hit.add('lift_caps')
                continue
            if not admits_sxy(C, sv, (q1, q2)):
                return (h, K), tuple(sorted(hit))
        hit.add('lift_fn')
        return False, tuple(sorted(hit))

    def lift_arg(self, cert, E1, E2, steps_t, steps_u):
        key = (E1, E2)
        if key not in self.fn_memo:
            self.fn_memo[key] = self._choose(E1, E2)
        rung, hit = self.fn_memo[key]
        self.hit.update(hit)
        if rung is None:
            return super().lift_arg(cert, E1, E2, steps_t, steps_u)
        if rung is False:
            return None
        self.gf_lifts += 1
        return lift_arg_gf(cert, E1, E2, steps_t, steps_u, rung[0], rung[1], self.fn_bounds)


class _G0Lift(_LiftMixin, D._Search):
    def __init__(self, bounds, fn_K, fn_bounds):
        D._Search.__init__(self, bounds)
        self._setup_lift(fn_K, fn_bounds)


class _GFLift(_LiftMixin, G._GFSearch):
    def __init__(self, bounds, fn_K, fn_bounds):
        G._GFSearch.__init__(self, bounds)
        self._setup_lift(fn_K, fn_bounds)


class LiftCert(D.Cert):
    """a Stage 449 certificate some of whose argument lifts use a GF function part: 'app' comp-1 layers may carry
    'fn': [h, K]; JSON format LIFT_FORMAT (stage449_desc.recheck refuses it; `recheck` here rebuilds it)"""
    __slots__ = ()

    def to_json(self):
        obj = json.loads(D.Cert.to_json(self))
        obj['format'] = LIFT_FORMAT
        return json.dumps(obj, sort_keys=True, separators=(',', ':'))

    @staticmethod
    def from_json(s):
        obj = json.loads(s) if isinstance(s, str) else s
        if obj.get('format') != LIFT_FORMAT:
            raise ValueError('not a %s certificate' % LIFT_FORMAT)
        if obj['verdict'] != 'separated':
            raise ValueError('a %s certificate is a separation' % LIFT_FORMAT)
        return LiftCert(obj['t'], obj['u'], 'separated', tuple(obj['path']), obj['leaf'], None)

    def root(self):
        """the stage447_sep.Cert for (t, u): stage449_desc.Cert.root with lift_arg_gf on the layers that carry 'fn'"""
        lf = self.leaf
        c = P.Cert(int(lf['sv']), tuple(tuple(int(x) for x in tr) for tr in lf['trans']),
                   tuple(tuple(int(x) for x in p) for p in lf['reach']), int(lf['q1']), int(lf['q2']),
                   tuple(lf['steps_t']), tuple(lf['steps_u']), lf['level'], int(lf['nstates']))
        nodes = []
        a, b = P.parse(self.t), P.parse(self.u)
        for e in self.path:
            a, b = P.replay(a, e['steps_t']), P.replay(b, e['steps_u'])
            nodes.append((a, b))
            comp = e['comp']
            if 'fn' in e and not (e['op'] == 'app' and comp == 1):
                raise ValueError('a function part on a layer that is not an argument lift')
            if e['op'] == 'hnf':
                if e['arity'] not in (1, 2) or comp not in range(e['arity']):
                    raise ValueError('bad hnf layer')
                ka, kb = P.spine(a), P.spine(b)
                if ka[0] != P.S or kb[0] != P.S or len(ka[1]) != e['arity'] or len(kb[1]) != e['arity']:
                    raise ValueError('hnf layer does not match the terms')
                a, b = ka[1][comp], kb[1][comp]
            elif e['op'] == 'app':
                if comp not in (0, 1) or a == P.S or b == P.S:
                    raise ValueError('bad app layer')
                a, b = a[comp], b[comp]
            else:
                raise ValueError('bad layer %r' % e['op'])
        for e, (a, b) in zip(reversed(self.path), reversed(nodes)):
            if e['op'] == 'hnf':
                c = P.lift(c, e['arity'], e['comp'], e['steps_t'], e['steps_u'])
            elif e['comp'] == 0:
                c = D.lift_app(c, e['steps_t'], e['steps_u'])
            elif 'fn' not in e:
                c = D.lift_arg(c, a[0], b[0], e['steps_t'], e['steps_u'])
            else:
                fn = e['fn']
                if not (isinstance(fn, list) and len(fn) == 2 and
                        all(type(x) is int and 0 <= x <= FN_MAX for x in fn)):
                    raise ValueError('bad function part %r' % (fn,))
                c = lift_arg_gf(c, a[0], b[0], e['steps_t'], e['steps_u'], fn[0], fn[1], RECHECK_BOUNDS)
        return c


def recheck(cert_json, t, u):
    """stage449_desc.recheck, extended to LiftCert: rebuild the root automaton and re-check it with
    stage447_sep.check; False on any defect"""
    try:
        obj = json.loads(cert_json) if isinstance(cert_json, str) else cert_json
    except ValueError:
        return False
    if not isinstance(obj, dict) or obj.get('format') != LIFT_FORMAT:
        return D.recheck(cert_json if isinstance(cert_json, str) else json.dumps(cert_json), t, u)
    try:
        cert = LiftCert.from_json(obj)
        if isinstance(t, str):
            t = P.parse(t)
        if isinstance(u, str):
            u = P.parse(u)
        if cert.t != P.show(t) or cert.u != P.show(u):
            return False
        return P.check(cert.root(), t, u)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, RecursionError, P.Cap):
        return False


def _annotate(path, leaf, c):
    """the path with 'fn': [h, K] on each argument layer lifted with GF(h, K), read off the root certificate's level
    (the leaf level, then one suffix per layer from the leaf up: '^<comp>' hnf, '^app', '^arg', '^argGF<h>.<K>')"""
    lv = c.level
    if not lv.startswith(leaf['level']):
        raise AssertionError('root level %r does not extend the leaf level %r' % (lv, leaf['level']))
    parts = lv[len(leaf['level']):].split('^')
    if parts[0] != '' or len(parts) - 1 != len(path):
        raise AssertionError('root level %r does not match a %d-layer path' % (lv, len(path)))
    out = []
    for e, sfx in zip(path, reversed(parts[1:])):
        e = dict(e)
        m = re.fullmatch(r'argGF(\d+)\.(\d+)', sfx)
        if e['op'] == 'hnf':
            ok = sfx == str(e['comp'])
        elif e['comp'] == 0:
            ok = sfx == 'app'
        else:
            ok = sfx == 'arg' or m is not None
            if m is not None:
                e['fn'] = [int(m.group(1)), int(m.group(2))]
        if not ok:
            raise AssertionError('level suffix %r does not match layer %r' % (sfx, e))
        out.append(e)
    return out


def _lift_phases(t, u, b, r, phases, fn_K, fn_bounds):
    """run the lift phases [(name, search class)] after the default verdict r (undecided with a rejected lift);
    the pure memo tables are shared between the phases"""
    stats = dict(r.stats)
    hit = set(r.bounds_hit) - {'max_round'}
    lift_rejected = False
    prev = None
    res = None
    for name, cls in phases:
        S = cls(b, fn_K, fn_bounds)
        if prev is not None:
            S.hnf_memo, S.g0_memo, S.split_memo, S.fn_memo = prev.hnf_memo, prev.g0_memo, prev.split_memo, prev.fn_memo
        if isinstance(S, G._GFSearch):
            S.gf_memo[(t, u)] = (None, ())          # GF-root on (t, u) already failed at these bounds (in r)
        res = G._passes(S, t, u, b, stats)
        hit |= G._hit(S, b)
        lift_rejected = lift_rejected or 'lift_rejected' in S.hit
        stats.update(phase=name, nodes=stats.get('nodes', 0) + S.nodes, gf_lifts=stats.get('gf_lifts', 0) +
                     S.gf_lifts)
        prev = S
        if res is not None:
            break
    if res is None:
        stats['lift_rejected'] = lift_rejected
        hit = tuple(x for x in BOUND_NAMES if x in hit)
        return D.Result('undecided' if hit else 'exhausted', hit, None, stats)
    ts, us = P.show(t), P.show(u)
    if res[0] == 'eq':
        cert = D.Cert(ts, us, 'convertible', witness=(tuple(res[1]), tuple(res[2])))
        if P.replay(t, cert.witness[0]) != P.replay(u, cert.witness[1]):
            raise AssertionError('convertible witness does not replay to a common term')
        return D.Result('convertible', (), cert, stats)
    _, path, leaf, c = res
    path = _annotate(path, leaf, c)
    cls = LiftCert if any('fn' in e for e in path) else D.Cert
    stats['root_level'] = c.level
    return G._sep_result(cls(ts, us, 'separated', tuple(path), leaf, None), t, u, c, stats)


def _check_lift_limits(fn_K, fn_bounds):
    """the lift phases may only make certificates LiftCert.root can rebuild under RECHECK_BOUNDS"""
    if fn_K > FN_MAX or any(getattr(fn_bounds, f) > getattr(RECHECK_BOUNDS, f) for f in _GF_CAPS):
        raise ValueError('GF lift limits exceed what recheck rebuilds (fn_K <= %d, GF caps <= bounds_for(%d))'
                         % (FN_MAX, LIFT_MAX_ROUND))


def _needs_lift(r):
    return r.verdict in ('undecided', 'exhausted') and r.stats.get('lift_rejected')


def desc_g0_lift(t, u, bounds=None, fn_K=6, fn_bounds=None):
    """stage449_desc.desc_g0; if it is undecided with a rejected argument lift, phase 'G0L' (the same descent with
    the GF function-part lift, rungs fn_rungs(fn_K), GF caps fn_bounds, default stage450_gf.Bounds())"""
    b = bounds or D.Bounds()
    fn_bounds = fn_bounds or G.Bounds()
    _check_lift_limits(fn_K, fn_bounds)
    r = D.desc_g0(t, u, b)
    if not _needs_lift(r):
        return r
    return _lift_phases(t, u, b, r, [('G0L', _G0Lift)], fn_K, fn_bounds)


def desc_gf_lift(t, u, bounds=None, fn_K=6):
    """stage450_gf.desc_gf; if it is undecided with a rejected argument lift, phases 'G0L' then 'GFL' (the G0 and GF
    descents with the GF function-part lift, rungs fn_rungs(fn_K), the bounds' GF caps)"""
    b = bounds or G.Bounds()
    _check_lift_limits(fn_K, b)
    r = G.desc_gf(t, u, b)
    if not _needs_lift(r):
        return r
    return _lift_phases(t, u, b, r, [('G0L', _G0Lift), ('GFL', _GFLift)], fn_K, b)


# --- CLI --------------------------------------------------------------------------------------------------------------
def run(setname, outp, R, start=0, count=None, join=False, lift='g0'):
    rows = J._read_set(setname)
    rows = rows[start:] if count is None else rows[start:start + count]
    fn = desc_gf_join_fast_dovetail if join else desc_gf_fast_dovetail
    with open(outp, 'w') as f:
        for k, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = fn(t, u, R, lift=lift)
            rec = {'set': setname, 'i': start + k, 'label': lab, 'verdict': r.label(), 'round': r.stats.get('round'),
                   'phase': r.stats.get('phase'), 'fast_K': r.stats.get('fast_K'), 'states': r.stats.get('states'),
                   'leaf_level': r.stats.get('leaf_level'), 'fast': r.stats.get('fast'), 'size': [P.size(t), P.size(u)]}
            if lift != 'g0':
                rec.update(lift=lift, root_level=r.stats.get('root_level'))
            if r.cert is not None:
                rec['checked'] = recheck(r.cert.to_json(), t, u)
            rec['sec'] = round(time.time() - t0, 2)            # reported only; no verdict depends on it
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()
            print(start + k, lab, rec['verdict'], rec['phase'], rec['round'], rec['fast_K'], rec['sec'], flush=True)


def summ(paths):
    out = {}
    for path in paths:
        recs = J.load(path)
        c = Counter()
        for r in recs:
            fam = r['label'].split(':')[0]
            c[(fam, r['verdict'].split('(')[0], r['round'], r['phase'], r.get('fast_K'))] += 1
        out[path] = {'rows': len(recs), 'checked': sum(r.get('checked') is True for r in recs),
                     'sec': round(sum(r['sec'] for r in recs), 1), 'by': sorted(c.items(), key=str)}
    return out


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 4:
        kw, join, rest = {}, False, argv[4:]
        i = 0
        while i < len(rest):
            if rest[i] == '--join':
                join, i = True, i + 1
            elif rest[i] == '--lift' and i + 1 < len(rest) and rest[i + 1] in LIFTS:
                kw['lift'] = rest[i + 1]
                i += 2
            elif rest[i] in ('--start', '--count') and i + 1 < len(rest):
                kw[rest[i][2:]] = int(rest[i + 1])
                i += 2
            else:
                raise SystemExit('unknown option %r' % rest[i])
        run(argv[1], argv[2], int(argv[3]), join=join, **kw)
    elif argv and argv[0] == 'summ' and len(argv) >= 2:
        for path, s in summ(argv[1:]).items():
            print('==', path, 'rows', s['rows'], 'checked', s['checked'], 'sec', s['sec'])
            for k, n in s['by']:
                print('  ', n, k)
    else:
        raise SystemExit('usage: run SET OUT R [--start N --count N] [--join] [--lift gf] | summ OUT...')


if __name__ == '__main__':
    main(sys.argv[1:])
