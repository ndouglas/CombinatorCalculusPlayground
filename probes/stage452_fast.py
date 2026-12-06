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
# * CLI (from probes/):
#     run SET OUT R [--start N --count N] [--join]   desc_gf_(join_)fast_dovetail(t, u, R) on rows of SET (a
#                                                    stage447_sep set file); JSONL {set, i, label, verdict, round,
#                                                    phase, fast_K, states, leaf_level, checked, sec}
#     summ OUT...                                    tallies by family / verdict / round / phase / K
#
# Memory: single process, one GF completion at a time (<= gf_max_trans transitions); run under
# memguard.sh 3000 timeout 900. Q19 measured the y29 rows at < 400 MB through round 1.
import json
import sys
import time
from collections import Counter

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage451_join as J

FAST_BOUND_NAMES = ('fast_K', 'fast_caps')
BOUND_NAMES = tuple(x for x in G.BOUND_NAMES if x != 'max_round') + FAST_BOUND_NAMES + ('max_round',)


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


def desc_gf_fast(t, u, B, done=None):
    """round B: the fast pass, then stage450_gf.desc_gf(t, u, stage450_gf.bounds_for(B)); a stage449_desc.Result"""
    g = fast_pass(t, u, B, done)
    fast = {'B': B, 'K_max': fast_K(B), 'tries': g.stats['tries']}
    if g.verdict == 'separated':
        cert = D.Cert(P.show(t), P.show(u), 'separated', (), D._leaf_record(g.cert, 'GF-root', 0), None)
        stats = {'phase': 'GF-fast', 'fast_K': g.stats['K'], 'fast': fast, 'nodes': 0, 'passes': 0, 'gf_runs': 0}
        return G._sep_result(cert, t, u, g.cert, stats)            # re-checks the root certificate on (t, u)
    r = G.desc_gf(t, u, G.bounds_for(B))
    r.stats['fast'] = fast
    if r.verdict == 'undecided':
        hit = set(r.bounds_hit) | set(g.bounds_hit)
        return D.Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, r.stats)
    return r


def _undecided(r, B):
    hit = set(r.bounds_hit) | {'max_round'}
    return D.Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, dict(r.stats, round=B))


def desc_gf_fast_dovetail(t, u, max_round=None):
    """desc_gf_fast(t, u, B) for B = 1, 2, ...: the first 'separated' / 'convertible' (round in stats['round'])"""
    r = D.Result('undecided', (), None, {'round': 0})
    done = set()
    B = 0
    while max_round is None or B < max_round:
        B += 1
        r = desc_gf_fast(t, u, B, done)
        r.stats['round'] = B
        if r.verdict in ('separated', 'convertible'):
            return r
    return _undecided(r, B)


def desc_gf_join_fast_dovetail(t, u, max_round=None):
    """per round B: the Stage 451 joiner at stage451_join.bounds_for(B) (a replayed witness -> 'convertible'), then
    desc_gf_fast(t, u, B); the first 'separated' / 'convertible' (round in stats['round'])"""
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
        r = desc_gf_fast(t, u, B, done)
        r.stats['round'] = B
        r.stats['join'] = why
        if r.verdict in ('separated', 'convertible'):
            return r
    return _undecided(r, B)


# --- CLI --------------------------------------------------------------------------------------------------------------
def run(setname, outp, R, start=0, count=None, join=False):
    rows = J._read_set(setname)
    rows = rows[start:] if count is None else rows[start:start + count]
    fn = desc_gf_join_fast_dovetail if join else desc_gf_fast_dovetail
    with open(outp, 'w') as f:
        for k, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = fn(t, u, R)
            rec = {'set': setname, 'i': start + k, 'label': lab, 'verdict': r.label(), 'round': r.stats.get('round'),
                   'phase': r.stats.get('phase'), 'fast_K': r.stats.get('fast_K'), 'states': r.stats.get('states'),
                   'leaf_level': r.stats.get('leaf_level'), 'fast': r.stats.get('fast'), 'size': [P.size(t), P.size(u)]}
            if r.cert is not None:
                rec['checked'] = D.recheck(r.cert.to_json(), t, u)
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
        raise SystemExit('usage: run SET OUT R [--start N --count N] [--join] | summ OUT...')


if __name__ == '__main__':
    main(sys.argv[1:])
