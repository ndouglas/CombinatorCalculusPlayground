# Stage 461, Task 2: the stream-phase census over all 84 kernel y (2,772 engine-state pairs; docs/rta97-r27-recon-
# 2026-12-07.md section 3, notes §53). The rung is stage461_phase (PhiAbs); this driver only schedules and records it.
#
# Passes:
#   U  one job per kernel y: the pair-independent automaton stage461_phase.uniform_build(y, q, K = 4, M = m_uniform(q)),
#      then every stage452_kcensus engine row of y run through it (stage461_phase.uniform_row's verdict rule: 'same' /
#      'merged' / 'uncovered' / a certificate). The driver builds each row's certificate from the automaton and checks
#      it ONCE itself (stage447_sep.check on the exact pair), instead of calling uniform_rows (whose uniform_row would
#      check it a second time: a check re-verifies the whole automaton, about as costly as the build for large y).
#      test_stage461_census.test_u_job_matches_uniform_rows holds the two to the same verdicts on y06.
#   P  one job per row NOT separated (checked = True) by the pass-U records given with --prior:
#      stage461_phase.phase_separate(t, u, y, q, K = 4, M = m_pair(q, p), caps), which returns 'separated' only after
#      check accepted its certificate; the driver checks that certificate AGAIN on the exact pair.
#   A row counts as separated only if the record says verdict 'separated' AND checked True. A certificate check rejects
#   is recorded as 'separated' with checked False (a defect to report, never a separation); phase_separate's own
#   RuntimeError on a rejected certificate is recorded as 'rejected'.
#   Budget stops (timeout, memory, not-run, lost) are UNDECIDED, as in Stage 454; 'cap', 'merged', 'same' and
#   'uncovered' are finished non-separations of this rung (not verdicts about the pair). UNDECIDED too is
#   'separated' with checked None ('check-cut' in the table): the guard fired inside the driver's re-check (records of
#   run p1, before the fix round; the fixed driver records 'timeout'); a later record supersedes it (budget_stop).
#
# M: m_uniform(q) = least M >= 2 with M not dividing q p for p = 1, 2, 3 (every row of y has p in 1..3);
#    m_pair(q, p) = least M >= 2 with M not dividing q p (the phase difference q p mod M is nonzero).
# Caps (--caps): 'default' = stage453_period.Caps() (60,000 states, 1,500,000 transitions, 15,000,000 configurations);
#    'raised' = RAISED (150,000 / 4,000,000 / 40,000,000: 2.5-2.7x, sized to stay under the 4 GB poolguard memcap; a
#    worker past the memcap is a 'memory' budget stop, never a verdict); 'tiny' only for the tests.
#
# Variant (Stage 462, --variant): the abstraction of both passes, stage462_yatom.VARIANTS = base (stage461_phase.PhiAbs,
#    the default and the Stage 461 runs) | yatom | ysatom. Every record carries it (records without it are base); a row
#    is one record per (pass, caps, variant). The table's union counts a row once, whichever variant separated it.
#
# CLI (from probes/):
#   run OUT U|P CAPS GUARD W [--memcap GB] [--deadline SEC] [--prior REC,..] [--only Y,..] [--redo REC,..]
#       [--variant V] [--open REC,..]
#       --redo (P only): re-run the rows whose pass-P record at CAPS in REC is a budget stop (budget_stop)
#       --open (P only): instead of --prior, the rows outside the Stage 452-454 union and not separated (checked)
#              by any record in REC (any pass, caps or variant)
#   plan [REC..]                  job counts per pass (P from the U records given)
#   collect OUT RUN=FILE ...      the committed records (gzip, mtime 0), each tagged with its run
#   table REC...                  the .out text (stdout)
import gzip
import json
import os
import signal
import sys
import time
from collections import Counter, defaultdict

import stage447_sep as P
import stage452_kcensus as KC
import stage453_period as PP
import stage454_census as S4
import stage461_phase as Z
import stage462_yatom as YA

HERE = os.path.dirname(os.path.abspath(__file__))
P454 = os.path.join(HERE, 'prototypes', 'stage454', 'census.jsonl.gz')
K = 4
BACKSTOP = 600
BUDGET = ('timeout', 'memory', 'not-run', 'lost')
PASSES = ('U', 'P')
RAISED = PP.Caps(maxst=150_000, maxtr=4_000_000, maxcf=40_000_000)
CAPS = {'default': PP.Caps(), 'raised': RAISED, 'tiny': PP.Caps(maxst=50, maxtr=500, maxcf=5_000)}


def m_pair(q, p):
    M = 2
    while (q * p) % M == 0:
        M += 1
    return M


def m_uniform(q):
    M = 2
    while any((q * p) % M == 0 for p in (1, 2, 3)):
        M += 1
    return M


def caps_of(name):
    if name not in CAPS:
        raise ValueError('caps must be one of %r, got %r' % (sorted(CAPS), name))
    return CAPS[name]


def yof(x):
    return KC.parse_label(x[4])[0]


def key(r):
    return (r['set'], r['i'])


# --- job selection ----------------------------------------------------------------------------------------------------
def select_u(rows, only=None):
    """the kernel y (one U job each), sorted by name"""
    ys = sorted({yof(x) for x in rows})
    return [y for y in ys if not only or y in only]


def sep_u(prior):
    return {key(r) for r in prior if r.get('pass') == 'U' and r['verdict'] == 'separated' and r.get('checked') is True}


def select_p(rows, prior, only=None):
    """the rows the U records in `prior` did not separate (checked = True)"""
    done = sep_u(prior)
    return [x for x in rows if (x[0], x[1]) not in done and (not only or yof(x) in only)]


def select_open(rows, recs):
    """the rows outside the Stage 452-454 union that no record in `recs` separated (checked; any pass, caps, variant)"""
    by = prior_union(rows)
    done = {k for k, src in by.items() if src} | {key(r) for r in recs if counted(r)}
    return [x for x in rows if (x[0], x[1]) not in done]


def select_redo(rows, recs, capn):
    """the rows whose current pass-P record at caps `capn` in `recs` is a budget stop (budget_stop)"""
    cur, _ = merged(recs)
    again = {key(r) for r in cur if r['pass'] == 'P' and r['caps'] == capn and budget_stop(r)}
    return [x for x in rows if (x[0], x[1]) in again]


# --- the worker -------------------------------------------------------------------------------------------------------
class Guard(Exception):
    pass


def _alarm(signum, frame):
    raise Guard()


def _show(v):
    return None if v is None else str(v)


def _base(x, pas, caps, k, M, variant='base'):
    s, i, a, b, lab = x
    rec = KC._base(s, i, lab, P.parse(a), P.parse(b))
    rec.update({'pass': pas, 'caps': caps, 'variant': variant, 'K': K, 'M': M, 'q': k.q, 'verdict': None,
                'checked': None,
                'states': None, 'trans': None, 'reach': None, 'v1': None, 'v2': None, 'reason': None})
    return rec


def _u_rows(aut, xs, recs):
    """per row: uniform_row's verdict rule, the certificate checked once (by this driver)"""
    for x, rec in zip(xs, recs):
        t, u = P.parse(x[2]), P.parse(x[3])
        try:
            q1, q2 = aut.run(t), aut.run(u)
        except ValueError as e:
            rec.update(verdict='uncovered', reason=str(e)[:200])
            continue
        rec.update(v1=_show(aut.C.V[q1][1]), v2=_show(aut.C.V[q2][1]))
        if q1 == q2:
            rec['verdict'] = 'same'
        elif (q1, q2) in aut.reach:
            rec['verdict'] = 'merged'
        else:
            cert = P.Cert(aut.sv, aut.trans, tuple(sorted(aut.reach)), q1, q2, (), (),
                          'phase-uniform:K=%d,M=%d' % (aut.ab.K, aut.ab.M), len(aut.C.V))
            rec.update(verdict='separated', checked=P.check(cert, t, u) is True)


def _p_row(x, k, M, caps, rec, abstraction=None):
    t, u = P.parse(x[2]), P.parse(x[3])
    try:
        r = Z.phase_separate(t, u, k.term, k.q, K=K, M=M, caps=caps, abstraction=abstraction)
    except RuntimeError as e:                       # phase_separate: check rejected its own certificate
        rec.update(verdict='rejected', checked=False, reason=str(e)[:200])
        return
    rec.update(states=r.states, trans=r.trans, reach=r.reach, v1=_show(r.v1), v2=_show(r.v2), reason=r.reason)
    ok = P.check(r.cert, t, u) is True if r.verdict == 'separated' else None   # a guard here leaves verdict None
    rec.update(verdict=r.verdict, checked=ok)


def task(job):
    """job (pas, target, caps, guard, deadline[, variant]); target = y name (U) or a stage452_kcensus row (P); variant
    defaults to 'base'. A list of records."""
    pas, target, capn, guard, deadline = job[:5]
    variant = job[5] if len(job) > 5 else 'base'
    caps = caps_of(capn)
    ab = YA.factory(variant)
    if pas == 'U':
        k = Z.kernel_y(target)
        M = m_uniform(k.q)
        xs = [x for x in KC.rows() if yof(x) == target]
    else:
        k = Z.kernel_y(yof(target))
        M = m_pair(k.q, KC.parse_label(target[4])[2])
        xs = [target]
    recs = [_base(x, pas, capn, k, M, variant) for x in xs]
    if deadline is not None:
        left = int(deadline - time.time())
        if left < 30:
            for r in recs:
                r.update(verdict='not-run', guard=guard, sec=0.0)
            return recs
        guard = min(guard, left)
    t0 = time.time()
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(guard)
    stop = None
    try:
        if pas == 'U':
            try:
                aut = Z.uniform_build(k.term, k.q, K, M, caps, abstraction=ab)
            except P.Cap as e:
                for r in recs:
                    r.update(verdict='cap', reason=str(e)[:200])
            else:
                bs = round(time.time() - t0, 2)
                for r in recs:
                    r.update(states=len(aut.C.V), trans=len(aut.trans), reach=len(aut.reach), build_sec=bs)
                _u_rows(aut, xs, recs)
        else:
            _p_row(target, k, M, caps, recs[0], ab)
    except Guard:
        stop = ('timeout', None)
    except MemoryError as e:                         # poolguard.MemoryCapExceeded
        stop = ('memory', str(e)[:200])
    finally:
        signal.alarm(0)
    for r in recs:
        if r['verdict'] is None:                     # rows a budget stop cut (rows finished before it keep theirs)
            r.update(verdict=stop[0], checked=None, err=stop[1])
        r.update(guard=guard, sec=round(time.time() - t0, 2))
    return recs


# --- the run ----------------------------------------------------------------------------------------------------------
def jobs_of(pas, capn, guard, deadline, prior=(), only=None, redo=None, variant='base', opn=None):
    YA.factory(variant)                             # fail fast on an unknown variant
    rows = KC.rows()
    if redo is not None:                            # P only: re-run the budget stops of earlier P records at capn
        rs = [x for x in select_redo(rows, redo, capn) if not only or yof(x) in only]
        return [('P', x, capn, guard, deadline, variant) for x in rs]
    if pas == 'U':
        ys = select_u(rows, only)
        size = {y: P.size(Z.kernel_y(y).term) for y in ys}
        return [('U', y, capn, guard, deadline, variant) for y in sorted(ys, key=lambda y: (size[y], y))]
    if opn is None:
        rs = select_p(rows, prior, only)
    else:
        rs = [x for x in select_open(rows, opn) if not only or yof(x) in only]
    return [('P', x, capn, guard, deadline, variant)
            for x in sorted(rs, key=lambda x: (len(x[2]) + len(x[3]), x[0], x[1]))]


def _jkey(job):
    return job[1] if job[0] == 'U' else (job[1][0], job[1][1])


def _rkey(rec):
    return rec['y'] if rec['pass'] == 'U' else key(rec)


def run(outp, pas, capn, guard, W, memcap=4.0, deadline=None, prior=None, only=None, redo=None, variant='base',
        opn=None):
    caps_of(capn)
    if redo is not None and pas != 'P':
        raise ValueError('--redo re-runs pass-P budget stops: pass must be P')
    if opn is not None and pas != 'P':
        raise ValueError('--open selects pass-P rows: pass must be P')
    dl = None if deadline is None else time.time() + deadline
    jobs = jobs_of(pas, capn, guard, dl, KC.load(prior) if prior else (), only, KC.load(redo) if redo else None,
                   variant, KC.load(opn) if opn is not None else None)
    pending = {_jkey(j): j for j in jobs}
    print('pass %s caps %s %s variant %s: %d jobs, guard %d s, %d workers, memcap %.1f GB, deadline %s' % (
        pas, capn, list(caps_of(capn)), variant, len(jobs), guard, W, memcap, deadline), flush=True)
    from poolguard import Pool
    pool = Pool(min(W, 32), mem_cap=int(memcap * 2**30), maxtasksperchild=1)
    t0 = time.time()
    try:
        with open(outp, 'w') as f:
            def emit(recs):
                for rec in recs:
                    f.write(json.dumps(rec, sort_keys=True) + '\n')
                f.flush()
                print(recs[0]['y'], len(recs), dict(Counter(r['verdict'] for r in recs)),
                      'checked', sum(r['checked'] is True for r in recs), 'M', recs[0]['M'],
                      'states', recs[0]['states'], 'sec', recs[0]['sec'], flush=True)
            it = pool.imap_unordered(task, jobs)
            while pending:
                try:
                    recs = it.next(timeout=guard + BACKSTOP)
                except StopIteration:
                    break
                except Exception as e:
                    print('backstop / error: %r; terminating the pool, %d jobs lost' % (e, len(pending)), flush=True)
                    pool.terminate()
                    pool = None
                    for j in pending.values():
                        tgt = j[1]
                        xs = [x for x in KC.rows() if yof(x) == tgt] if pas == 'U' else [tgt]
                        k = Z.kernel_y(tgt if pas == 'U' else yof(tgt))
                        M = m_uniform(k.q) if pas == 'U' else m_pair(k.q, KC.parse_label(tgt[4])[2])
                        lost = [_base(x, pas, capn, k, M, variant) for x in xs]
                        for r in lost:
                            r.update(verdict='lost', guard=guard, err=repr(e)[:200], sec=0.0)
                        emit(lost)
                    pending = {}
                    break
                pending.pop(_rkey(recs[0]), None)
                emit(recs)
    except BaseException:
        if pool is not None:
            pool.terminate()
            pool = None
        raise
    finally:
        if pool is not None:
            pool.terminate()
            pool.join()
        print('wall %.0f s' % (time.time() - t0), flush=True)


def collect(outp, specs):
    with gzip.GzipFile(outp, 'wb', mtime=0, compresslevel=9) as g:
        for spec in specs:
            run_, path = spec.split('=', 1)
            for r in KC.load([path]):
                r['run'] = run_
                g.write((json.dumps(r, sort_keys=True) + '\n').encode())


# --- summary ----------------------------------------------------------------------------------------------------------
def variant_of(r):
    return r.get('variant', 'base')


def rkey(r):
    return (r['pass'], r['caps'], variant_of(r), r['set'], r['i'])


def budget_stop(r):
    """a budget stop: timeout / memory / not-run / lost, or 'separated' whose driver check never finished (checked None;
    the run before the fix round recorded a guard inside the driver's re-check this way)"""
    return r['verdict'] in BUDGET or (r['verdict'] == 'separated' and r.get('checked') is None)


def merged(recs):
    """one record per (pass, caps, row), in record order: a later record replaces an earlier budget stop only; any other
    duplicate is a ValueError. Returns (current records, superseded records)."""
    cur, old = {}, []
    for r in recs:
        k = rkey(r)
        if k in cur:
            if not budget_stop(cur[k]):
                raise ValueError('row %s recorded twice (first verdict %s)' % (k, cur[k]['verdict']))
            old.append(cur[k])
        cur[k] = r
    return sorted(cur.values(), key=lambda r: (r['pass'], r['caps'], variant_of(r), r['y'], r['n'], r['p'])), old


def counted(r):
    return r['verdict'] == 'separated' and r.get('checked') is True


def prior_union(rows):
    """the Stage 452-454 union: row key -> set of sources (stage454_census.union over the committed records)"""
    r452, r453 = S4.load_prior()
    return S4.union(rows, r452, r453, KC.load([P454]))


def summary(paths):
    rows = KC.rows()
    raw = KC.load(paths)
    cur, old = merged(raw)
    by = prior_union(rows)
    s461 = {key(r) for r in cur if counted(r)}
    sbase = {key(r) for r in cur if counted(r) and variant_of(r) == 'base'}
    prior = {k for k, s in by.items() if s}
    byvar = defaultdict(set)
    for r in cur:
        if counted(r):
            byvar[variant_of(r)].add(key(r))
    ys = sorted({yof(x) for x in rows})
    lab = {(x[0], x[1]): KC.parse_label(x[4]) for x in rows}
    sep_y = {lab[k][0] for k in s461}
    uni_y = {lab[k][0] for k in s461 | prior}
    return dict(rows=len(rows), raw=raw, cur=cur, old=old, lab=lab, prior=len(prior), sep461=len(s461),
                new=len(s461 - prior), newkeys=sorted(s461 - prior, key=lambda k: lab[k][:3]),
                union=len(s461 | prior), base_union=len(sbase | prior), gain=len(s461 - sbase - prior),
                gainkeys=sorted(s461 - sbase - prior, key=lambda k: lab[k][:3]), byvar=dict(byvar),
                none461=[y for y in ys if y not in sep_y],
                none_union=[y for y in ys if y not in uni_y],
                rejected=[r for r in cur if r['verdict'] in ('separated', 'rejected') and r.get('checked') is False],
                cut=[r for r in cur if r['verdict'] == 'separated' and r.get('checked') is None],
                s461=s461, prior_keys=prior)


def _vc(rr):
    c = Counter('separated' if counted(r) else 'sep-REJECTED' if r['verdict'] == 'separated' and r.get('checked') is False
                else 'check-cut' if r['verdict'] == 'separated' else r['verdict'] for r in rr)
    return ', '.join('%s %d' % kv for kv in sorted(c.items()))


RUNS = {  # the lefford runs (~/ccp/s461, 2026-12-07/08, Python 3.11); run tag -> parameters
    'u': 'U, caps default, all 84 y, guard 5,400 s, 20 workers, memcap 4 GB, deadline 7,200 s, wall 5,548 s',
    'p1': 'P, caps raised, the not-separated rows of the 42 y U had finished by then (prior: a U snapshot), guard 600 s, '
          '16 workers, memcap 4 GB, deadline 14,400 s (reached), wall 14,400 s; concurrent with the end of u, p2, ur',
    'p2': 'P, caps raised, the not-separated rows of the 11 y U finished last (prior: u), guard 600 s, 8 workers, '
          'memcap 2 GB, deadline 14,400 s (reached), wall 14,401 s; concurrent with p1 (summed memcaps 64 + 16 GB)',
    'ur': 'U, caps raised, the 39 y whose U job capped, guard 3,000 s, 16 workers, memcap 4 GB, deadline 4,800 s, '
          'wall 3,000 s; after p1, concurrent with p2',
    'p3': 'fix round: P, caps raised, --redo of the 33 yX00 budget stops of p1 (19 check-cut + 14 timeout), '
          'guard 1,500 s, 20 workers, memcap 4 GB, deadline 3,000 s, wall 2,013 s; after p2',
    # Stage 462 (~/ccp/s462, 2026-12-08, Python 3.11), variant yatom
    'yu': 'Stage 462: U, variant yatom, caps default, all 84 y, guard 5,400 s, 20 workers, memcap 4 GB, deadline '
          '10,800 s, wall 5,790 s',
    'yp1': 'Stage 462: P, variant yatom, caps raised, --open (452-454 union + Stage 461 + a yu snapshot) on the 9 y '
           'compY holdY y04 y08 y10 y11 y14 y17 y19, guard 600 s, 8 workers, memcap 4 GB, deadline 14,400 s, '
           'wall 3,986 s; concurrent with the end of yu',
    'yp2': 'Stage 462: P, variant yatom, caps raised, --open (452-454 union + Stage 461 + yu) on the 10 y y21 y22 '
           'y27 y28 yL00 yL03 yT01 yU12 yX01 yX02, guard 600 s, 12 workers, memcap 4 GB, deadline 14,400 s, '
           'wall 6,962 s; after yu, concurrent with yp1',
}


def table(paths):
    s = summary(paths)
    cur, lab = s['cur'], s['lab']
    L = []
    w = L.append
    w('Stages 461-462: the stream-phase census (K = %d; variants %s) -- table of %s' % (
        K, ', '.join(sorted({variant_of(r) for r in cur})) or '-', ', '.join(
        os.path.basename(p) for p in paths)))
    w('=' * 118)
    w('[checked] = a certificate accepted by stage447_sep.check on the exact pair (by this driver; pass P also inside')
    w('phase_separate). timeout / memory / not-run / lost are budget stops: UNDECIDED. cap / merged / same / uncovered are')
    w('finished non-separations of this rung, not verdicts about the pair (every row is [kernel] non-convertible by')
    w("Theorem S'). U: M = m_uniform(q); P: M = m_pair(q, p). Caps: default %s, raised %s." % (
        list(CAPS['default']), list(CAPS['raised'])))
    w('')
    w('(R) runs')
    w('-' * 118)
    for tag in sorted({r.get('run') for r in s['raw']}, key=str):
        rr = [r for r in s['raw'] if r.get('run') == tag]
        w('  run %-6s %4d records  %s' % (tag, len(rr), RUNS.get(tag, '-')))
    w('  records %d; current (one per pass x caps x row) %d; superseded budget stops %d' % (
        len(s['raw']), len(cur), len(s['old'])))
    w('  separated records checked = True %d; certificate REJECTED by check (checked False) %d; check-cut (driver check' % (
        sum(counted(r) for r in cur), len(s['rejected'])))
    w('    cut by the guard, checked None: a budget stop) %d' % len(s['cut']))
    w('')
    w('(P) per pass x caps x variant: verdict counts [separated = checked]')
    w('-' * 118)
    groups = defaultdict(list)
    for r in cur:
        groups[(r['pass'], r['caps'], variant_of(r))].append(r)
    for g in sorted(groups):
        rr = groups[g]
        w('  %s/%s/%-7s %4d rows over %2d y: %s' % (g[0], g[1], g[2], len(rr), len({r['y'] for r in rr}), _vc(rr)))
        sep = [r for r in rr if counted(r)]
        if sep and sep[0].get('states') is not None:
            w('      states at separation: min %d, max %d; job sec max %.0f' % (
                min(r['states'] for r in sep), max(r['states'] for r in sep), max(r['sec'] for r in sep)))
    w('')
    w('(Y) per y, per pass x caps x variant: rows / outcome counts')
    w('-' * 118)
    for y in sorted({r['y'] for r in cur}):
        parts = []
        for g in sorted(groups):
            rr = [r for r in groups[g] if r['y'] == y]
            if rr:
                ms = ','.join(str(m) for m in sorted({r.get('M') for r in rr}, key=str))
                parts.append('%s/%s/%s[M%s] %s' % (g[0], g[1], g[2], ms, _vc(rr)))
        w('  %-6s q=%s  %s' % (y, next(r.get('q') for r in cur if r['y'] == y), ' | '.join(parts)))
    w('')
    w('(U) UNION with Stages 452-454 [checked]')
    w('-' * 118)
    w('  Stage 452-454 union %d of %d; these records separate %d rows; newly separated (outside 452-454) %d' % (
        s['prior'], s['rows'], s['sep461'], s['new']))
    for v in sorted(s['byvar']):
        w('    variant %-7s separates %4d rows (%d outside the 452-454 union)' % (
            v, len(s['byvar'][v]), len(s['byvar'][v] - s['prior_keys'])))
    w('  union separated %d of %d rows; still open %d' % (s['union'], s['rows'], s['rows'] - s['union']))
    w('  newly separated relative to the 452-454 + base-variant union (%d): %d' % (s['base_union'], s['gain']))
    w('  y with no row separated by these records (%d): %s' % (len(s['none461']), ' '.join(s['none461']) or '-'))
    w('  y with no row separated in the union (%d): %s' % (len(s['none_union']), ' '.join(s['none_union']) or '-'))
    w('')
    w('(G) rows separated only by a non-base variant (%d), per y: n.p pair' % s['gain'])
    w('-' * 118)
    gy = defaultdict(list)
    for k in s['gainkeys']:
        y, n, p, a, b = lab[k]
        gy[y].append('%d.%d:%d.%d~%d.%d' % (n, p, *a, *b))
    for y in sorted(gy):
        w('  %-6s %2d  %s' % (y, len(gy[y]), ' '.join(gy[y])))
    w('')
    w('(N) newly separated rows (%d), per y: n.p pair' % s['new'])
    w('-' * 118)
    ny = defaultdict(list)
    for k in s['newkeys']:
        y, n, p, a, b = lab[k]
        ny[y].append('%d.%d:%d.%d~%d.%d' % (n, p, *a, *b))
    for y in sorted(ny):
        w('  %-6s %2d  %s' % (y, len(ny[y]), ' '.join(ny[y])))
    w('')
    still = [k for k in lab if k not in s['s461'] and k not in s['prior_keys']]
    sy = Counter(lab[k][0] for k in still)
    w('(S) still-open rows (%d), per y: %s' % (len(still), ', '.join('%s %d' % kv for kv in sorted(sy.items()))
                                               or '-'))
    return '\n'.join(L) + '\n'


def plan(prior):
    pr = KC.load(prior) if prior else ()
    print('U', len(jobs_of('U', 'default', 1, None)))
    js = jobs_of('P', 'default', 1, None, pr)
    print('P', len(js), ' '.join('%s:%d' % kv for kv in sorted(Counter(yof(j[1]) for j in js).items())))


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 6 and argv[2] in PASSES:
        kw, rest, i = {}, argv[6:], 0
        while i < len(rest):
            o, v = rest[i], rest[i + 1]
            if o == '--memcap':
                kw['memcap'] = float(v)
            elif o == '--deadline':
                kw['deadline'] = int(v)
            elif o == '--prior':
                kw['prior'] = v.split(',')
            elif o == '--only':
                kw['only'] = set(v.split(','))
            elif o == '--redo':
                kw['redo'] = v.split(',')
            elif o == '--variant':
                kw['variant'] = v
            elif o == '--open':
                kw['opn'] = v.split(',')
            else:
                raise SystemExit('unknown option %r' % o)
            i += 2
        run(argv[1], argv[2], argv[3], int(argv[4]), int(argv[5]), **kw)
    elif argv and argv[0] == 'plan':
        plan(argv[1:])
    elif argv and argv[0] == 'collect' and len(argv) >= 3:
        collect(argv[1], argv[2:])
    elif argv and argv[0] == 'table' and len(argv) >= 2:
        sys.stdout.write(table(argv[1:]))
    else:
        raise SystemExit('usage: run OUT U|P CAPS GUARD W [options] | plan [REC..] | collect OUT RUN=FILE... | '
                         'table REC...')


if __name__ == '__main__':
    main(sys.argv[1:])
