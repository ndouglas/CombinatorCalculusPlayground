# Stage 453, Task 3: the period-rung census of the engine family (docs/superpowers/specs/2026-12-06-period-rung-design.md,
# Goals 3-4).
#
# Rows: stage452_kcensus.rows() -- prototypes/stage452/engine.txt + engine_ext.txt, 84 kernel y x 33 = 2,772 engine-state
# pairs (saw2E y (saw2St s0 n) vs saw2E y (saw2St s0 (n+p)), non-convertible by Theorem S', label `[kernel]`).
#
# Per row: the rungs of a ladder, in order, each by stage453_period.period_separate (nothing reimplemented); the first
# separating rung wins; otherwise the verdict is period_fast's rule ('rejected' if a rung was rejected, else 'cap' if a
# rung capped, else 'merged'). The loop is period_fast's, unrolled here only so that a row stopped by its wall-clock
# guard keeps the rungs it finished (tested equal to period_fast).
#   * 'separated' is returned by period_separate ONLY after stage447_sep.check accepted the certificate on the exact
#     pair; the record says checked = True.
#   * Budget stops (UNDECIDED, never a verdict about the pair): 'timeout' (per-row wall-clock guard, signal.alarm in
#     the worker; `rung` = the rung running when it fired), 'memory' (poolguard per-worker RSS cap; `rung` likewise),
#     'not-run' (run deadline passed before the row started), 'lost' (the parent's backstop: no result for
#     GUARD + BACKSTOP s, pool terminated). The guard / caps decide only WHETHER a verdict is recorded, never which one.
#   * Pool: poolguard.Pool, maxtasksperchild=1 (each row in a fresh worker; a worker over its cap never gets another
#     row); workers die with the parent; the parent terminates the pool on any error / SIGTERM.
# Passes: 'main' (PERIOD_LADDER, K 4-6 x m 2-5, default caps) on all rows; 'hard' (HARD_LADDER, K 4-8 x m 2-5, larger
# caps, longer guard) on a sample of the hard y (y00, y14, y17 + every y with no separated row in the main pass).
# A row may have several records in one pass: the full-ladder record and per-K jobs (--ks; the ladder's rungs at one K,
# m 2-5), run because a slow K = 4 rung (timeout) would otherwise starve K = 5, 6. `final` reads a row off all its
# records: the separated record with the least (K, m), with `open_below` = the K' < K never finished at every m (so the
# least separating K is not known there); else the full-ladder record. The committed runs (RUNS) are: pilot + main
# (full ladder), k5 / k6 (per-K jobs on the rows still undecided), hard.
#
# Record (JSONL): stage452_kcensus._base fields {set, i, label, y, n, p, a: [j, b], b: [j, b], size} + {pass, verdict,
#   K, m, states, tries: [[K, m, verdict, states-or-cap-reason]...], rung, checked, guard, caps, sec, run}; 'sec' is
#   reported only.
#
# Residue classification (R20): a pair (j, b) ~ (j', b') is residue-distinct mod m iff j != j' or b != b' (mod m).
#   R20's law is a property of the shared value-only automaton; the per-pair rung may separate residue-EQUAL pairs
#   ("beyond residue", an observation). The informative failure is a residue-DISTINCT pair merged at a rung (K, m).
#
# CLI (from probes/):
#   run OUT PASS GUARD W [--only Y,..] [--sample N] [--memcap GB] [--deadline SEC] [--retry REC,..] [--hardfrom REC,..]
#       [--skip REC,..] [--sample-hard N] [--ks K,..] [--undecided REC,..]
#       PASS main | hard; --sample N: hard pass, the first N rows of each y (by n, p); --hardfrom: main-pass records
#       giving the y with no separated row (added to y00, y14, y17); --retry: only rows whose record is a budget stop;
#       --skip: rows already recorded in this pass (any verdict) are not run; --sample-hard N: the first N rows of
#       y00, y14, y17 (default: --sample); --ks K,..: one job per (row, K), each running the ladder's rungs at that K
#       (so a slow small K does not starve a larger one); --undecided: only rows that no record of this pass in REC
#       separated
#   collect OUT RUN=FILE ...                the committed records (gzip, mtime 0), each record tagged with its run
#   table REC...                            the .out text (stdout)
import gzip
import json
import os
import signal
import sys
import time
from collections import Counter, defaultdict

import stage452_kcensus as KC
import stage453_period as PR
import stage447_sep as P

HERE = os.path.dirname(os.path.abspath(__file__))
HARD_Y = ('y00', 'y14', 'y17')
HARD_LADDER = [(K, m) for K in (4, 5, 6, 7, 8) for m in (2, 3, 4, 5)]
HARD_CAPS = PR.Caps(maxst=400_000, maxtr=12_000_000, maxcf=120_000_000)
LADDERS = {'main': (PR.PERIOD_LADDER, PR.Caps()), 'hard': (HARD_LADDER, HARD_CAPS)}
BACKSTOP = 600                                  # parent: no result for GUARD + BACKSTOP s -> terminate the pool
BUDGET = ('timeout', 'memory', 'not-run', 'lost')   # budget stops: undecided, a later run may supersede them
P452 = os.path.join(HERE, 'prototypes', 'stage452', 'kcensus_fast.jsonl.gz')


class Guard(Exception):
    pass


def _alarm(signum, frame):
    raise Guard()


def combine(tries):
    """period_fast's verdict rule over finished rungs [[K, m, verdict, x]...]"""
    for K, m, v, x in tries:
        if v == 'separated':
            return v
    vs = {x[2] for x in tries}
    return 'rejected' if 'rejected' in vs else 'cap' if 'cap' in vs else 'merged'


def ladder_run(t, u, ladder, caps, tries, cur):
    """period_fast(t, u, ladder, caps), unrolled: appends each finished rung to `tries`, sets cur[0] to the running
    rung; returns (verdict, K, m, states)"""
    for K, m in ladder:
        cur[0] = [K, m]
        v, info = PR.period_separate(t, u, K, m, caps=caps)
        tries.append([K, m, v, info.get('states', info.get('reason'))])
        if v == 'separated':
            cur[0] = None
            return v, K, m, info['states']
    cur[0] = None
    return combine(tries), None, None, None


def task(job):
    s, i, a, b, lab, pas, guard, deadline, ks = job
    ladder, caps = LADDERS[pas]
    if ks:                                      # a per-K job: only the rungs with K in ks, in ladder order
        ladder = [(K, m) for K, m in ladder if K in ks]
    t, u = P.parse(a), P.parse(b)
    rec = KC._base(s, i, lab, t, u)
    rec.update(**{'pass': pas, 'ks': ks, 'K': None, 'm': None, 'states': None, 'rung': None, 'caps': list(caps)})
    if deadline is not None:
        left = int(deadline - time.time())
        if left < 30:
            rec.update(verdict='not-run', tries=[], guard=guard, sec=0.0)
            return rec
        guard = min(guard, left)
    rec['guard'] = guard
    tries, cur = [], [None]
    t0 = time.time()
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(guard)
    try:
        v, K, m, st = ladder_run(t, u, ladder, caps, tries, cur)
        signal.alarm(0)                         # cancel before recording: no Guard can land mid-update
        rec.update(verdict=v, K=K, m=m, states=st)
        if v == 'separated':
            rec['checked'] = True               # period_separate returned it only after stage447_sep.check
    except Guard:
        rec.update(verdict='timeout', rung=cur[0])
    except MemoryError as e:                    # poolguard.MemoryCapExceeded
        rec.update(verdict='memory', rung=cur[0], err=str(e)[:200])
    finally:
        signal.alarm(0)
    rec['tries'] = tries
    rec['sec'] = round(time.time() - t0, 2)     # reported only
    return rec


def load(paths):
    return KC.load(paths)


def jkey(r):
    """a record's job: (pass, set, i, ks)"""
    return (r['pass'], r['set'], r['i'], tuple(r.get('ks') or ()))


def merged(recs):
    """one record per job (pass, row, ks), in record order: a later record replaces an earlier one only if the earlier is a
    budget stop; anything else is a duplicate (ValueError). Returns (records sorted by pass, y, n, p; superseded)."""
    cur, old = {}, []
    for r in recs:
        k = jkey(r)
        if k in cur:
            if cur[k]['verdict'] not in BUDGET:
                raise ValueError('row %s recorded twice (first verdict %s)' % (k, cur[k]['verdict']))
            old.append(cur[k])
        cur[k] = r
    return sorted(cur.values(), key=lambda r: (r['pass'], r['y'], r['n'], r['p'], tuple(r.get('ks') or ()))), old


def hard_ys(main_recs):
    """y00, y14, y17 + every y with no separated row in the main pass"""
    ys = defaultdict(int)
    for r in main_recs:
        ys[r['y']] += r['verdict'] == 'separated'
    return sorted(set(HARD_Y) | {y for y, c in ys.items() if c == 0})


def run(outp, pas, guard, W, only=None, sample=None, memcap=2.3, deadline=None, retry=None, hardfrom=None,
        skip=None, sample_hard=None, ks=None, undecided=None):
    rs = KC.rows()
    if pas == 'hard':
        ys = set(HARD_Y) | (set(hard_ys(merged(load(hardfrom))[0])) if hardfrom else set())
        only = set(only or ()) | ys
    if only:
        rs = [x for x in rs if KC.parse_label(x[4])[0] in only]
    if sample:                                   # the first `sample` rows of each y (`sample_hard` for y00, y14,
        by = defaultdict(list)                   # y17), by (n, p)
        for x in rs:
            by[KC.parse_label(x[4])[0]].append(x)
        rs = [x for y in sorted(by) for x in sorted(by[y], key=lambda x: KC.parse_label(x[4])[1:3])[
            :(sample_hard or sample) if y in HARD_Y else sample]]
    if skip:                                     # rows already recorded in this pass (any verdict)
        done = {(r['set'], r['i']) for r in load(skip) if r['pass'] == pas}
        rs = [x for x in rs if (x[0], x[1]) not in done]
    if undecided:                                # only rows not separated by any record of this pass
        fin = final([r for r in merged(load(undecided))[0] if r['pass'] == pas])
        rs = [x for x in rs if (x[0], x[1]) in fin and fin[(x[0], x[1])]['verdict'] != 'separated']
    if retry:
        cur, _ = merged(load(retry))
        again = {(r['set'], r['i']) for r in cur if r['pass'] == pas and r['verdict'] in BUDGET}
        rs = [x for x in rs if (x[0], x[1]) in again]
    dl = None if deadline is None else time.time() + deadline
    jobs = [(s, i, a, b, lab, pas, guard, dl, k) for s, i, a, b, lab in rs for k in ([[K] for K in ks] if ks
                                                                                  else [None])]
    jobs.sort(key=lambda j: (j[8] or [0], len(j[2]) + len(j[3]), j[0], j[1]))   # cheapest first: under a deadline
    pending = {(j[0], j[1], tuple(j[8] or ())): j for j in jobs}                # the unfinished jobs are costliest
    from poolguard import Pool
    pool = Pool(min(W, 32), mem_cap=int(memcap * 2**30), maxtasksperchild=1)
    t0 = time.time()
    try:
        with open(outp, 'w') as f:
            def emit(rec):
                f.write(json.dumps(rec, sort_keys=True) + '\n')
                f.flush()
                print(rec['y'], rec['n'], rec['p'], rec['verdict'], rec['K'], rec['m'], rec['states'], rec['rung'],
                      rec['sec'], flush=True)
            it = pool.imap_unordered(task, jobs)
            while pending:
                try:
                    rec = it.next(timeout=guard + BACKSTOP)
                except StopIteration:
                    break
                except Exception as e:           # backstop (multiprocessing.TimeoutError) or a worker error
                    print('backstop / error: %r; terminating the pool, %d rows lost' % (e, len(pending)), flush=True)
                    pool.terminate()
                    pool = None
                    for s, i, a, b, lab, _, _, _, k in pending.values():
                        rec = KC._base(s, i, lab, P.parse(a), P.parse(b))
                        rec.update(**{'pass': pas, 'ks': k, 'verdict': 'lost', 'K': None, 'm': None, 'states': None,
                                      'rung': None, 'tries': [], 'guard': guard, 'err': repr(e)[:200], 'sec': 0.0})
                        emit(rec)
                    pending = {}
                    break
                pending.pop((rec['set'], rec['i'], tuple(rec.get('ks') or ())), None)
                emit(rec)
    except BaseException:
        if pool is not None:
            pool.terminate()
            pool = None
        raise
    finally:
        if pool is not None:                     # every job has returned (or was recorded 'lost'): terminate rather
            pool.terminate()                     # than close + join, which waited forever on a worker deadlocked at
            pool.join()                          # fork (0 CPU, never took a task) after the main pass
        print('wall %.0f s' % (time.time() - t0), flush=True)


def collect(outp, specs):
    with gzip.GzipFile(outp, 'wb', mtime=0, compresslevel=9) as g:
        for spec in specs:
            run_, path = spec.split('=', 1)
            for r in load([path]):
                r['run'] = run_
                g.write((json.dumps(r, sort_keys=True) + '\n').encode())


# --- summary --------------------------------------------------------------------------------------------------------
def residue_distinct(a, b, m):
    """(j, b) and (j', b') differ mod m"""
    return (a[0] - b[0]) % m != 0 or (a[1] - b[1]) % m != 0


def beyond_residue(r):
    """a separated row whose pair is residue-EQUAL mod its separating m (an observation, not a violation)"""
    return r['verdict'] == 'separated' and not residue_distinct(r['a'], r['b'], r['m'])


def residue_merged(r):
    """the rungs (K, m) at which a residue-DISTINCT pair was merged (the informative failure)"""
    return [(K, m) for K, m, v, _ in r['tries'] if v == 'merged' and residue_distinct(r['a'], r['b'], m)]


def j_only(r, m):
    """residue-distinct mod m through j alone: b == b' (mod m), j != j' (mod m)"""
    return (r['a'][1] - r['b'][1]) % m == 0 and (r['a'][0] - r['b'][0]) % m != 0


def sep_ks(recs):
    """per y: the K at which some row of the y separated"""
    out = defaultdict(set)
    for r in recs:
        if r['verdict'] == 'separated':
            out[r['y']].add(r['K'])
    return out


def key(r):
    return (r['set'], r['i'])


def compare(recs453, recs452):
    """(newly decided: separated here, not in 452; lost: separated in 452, not here), keyed rows of 453 / 452"""
    s3 = {key(r) for r in recs453 if r['verdict'] == 'separated'}
    s2 = {key(r) for r in recs452 if r['verdict'] == 'separated'}
    return sorted(s3 - s2), sorted(s2 - s3)


def finished_ks(recs, ms=(2, 3, 4, 5)):
    """the K whose rungs (K, m), m in ms, all finished without separation ('merged' / 'same') in some record"""
    done = defaultdict(set)
    for r in recs:
        for K, m, v, _ in r['tries']:
            if v in ('merged', 'same'):
                done[K].add(m)
    return {K for K, s in done.items() if s >= set(ms)}


def final(recs):
    """per row, over all its records (passes, full-ladder and per-K jobs): the separated record with the least (K, m)
    (main before hard), with 'open_below' = the K' < K (from 4) not excluded (no record finished every m at K');
    otherwise the main full-ladder record (else the first record), with 'jobs' = all its records"""
    rows = defaultdict(list)
    for r in recs:
        rows[key(r)].append(r)
    out = {}
    for k, rs in rows.items():
        sep = [r for r in rs if r['verdict'] == 'separated']
        if sep:
            r = dict(min(sep, key=lambda r: (r['K'], r['m'], r['pass'] != 'main')))
            fk = finished_ks(rs)
            r['open_below'] = [K for K in range(4, r['K']) if K not in fk]
        else:
            full = [r for r in rs if r['pass'] == 'main' and not r.get('ks')]
            r = dict((full or rs)[0])
        r['jobs'] = rs
        out[k] = r
    return out


def y_profile(rs):
    """per y (final rows): rows, separated, kmin = min separating K, K_y = max over the y's rows of each row's least
    separating K within the ladder (K >= 4; "every row separates at some K <= K_y", not "at K_y": separation is not
    shown monotone in K), m Counter, full, open = separated rows whose K has a smaller K not excluded (open_below).
    K_y is the least uniform K for those rows only where open = 0; otherwise an upper bound (ky_ub). Likewise kmin_ub: a row
    separating at kmin has open_below, so kmin is an upper bound on the y's least separating K."""
    sep = [r for r in rs if r['verdict'] == 'separated']
    Ks = [r['K'] for r in sep]
    kmin = min(Ks) if Ks else None
    op = sum(bool(r.get('open_below')) for r in sep)
    return dict(rows=len(rs), sep=len(sep), kmin=kmin, ky=max(Ks) if Ks else None,
                m=Counter(r['m'] for r in sep), full=len(sep) == len(rs), open=op, ky_ub=op > 0,
                kmin_ub=any(r.get('open_below') for r in sep if r['K'] == kmin))


def _kfmt(k, ub):
    """a K, '<=K' when only an upper bound, '-' when none"""
    return '-' if k is None else ('<=%d' % k if ub else '%d' % k)


def dup_ys(rows=None):
    """groups of y (>= 2) whose 33 rows are term-for-term identical (the Stage 452 row set): {y: representative}"""
    by = defaultdict(list)
    for s_, i, a, b, lab in (rows if rows is not None else KC.rows()):
        y, n, p, _, _ = KC.parse_label(lab)
        by[y].append((n, p, a, b))
    groups = defaultdict(list)
    for y, rs in by.items():
        groups[tuple(sorted(rs))].append(y)
    out = {}
    for ys in groups.values():
        if len(ys) > 1:
            rep_ = sorted(ys, key=lambda y: (not y.startswith('y') or not y[1:].isdigit(), y))[0]
            for y in ys:
                out[y] = rep_
    return out


def distinct(ys, dup):
    """the number of distinct y in ys (a duplicate counts once, by its representative)"""
    return len({dup.get(y, y) for y in ys})


def classify_merges(recs):
    """residue-distinct merges of `recs` (one pass), classified against the separations of the SAME records:
    (flat [(rec, (K, m))], sharp: at a K where the y separates other rows, hi: at a K >= the y's K_y)"""
    flat = [(r, k) for r in recs for k in residue_merged(r)]
    ks = sep_ks(recs)
    sharp = [(r, k) for r, k in flat if k[0] in ks.get(r['y'], ())]
    ky = {y: max(v) for y, v in ks.items()}
    hi = [(r, k) for r, k in flat if r['y'] in ky and k[0] >= ky[r['y']]]
    return flat, sharp, hi


def _st(r):
    return '%d.%d~%d.%d' % (*r['a'], *r['b'])


def _row(r):
    return '%s n=%d p=%d %s' % (r['y'], r['n'], r['p'], _st(r))


def _job(r):
    """one record, compact: ladder (full / K..), verdict, rung reached, finished rungs"""
    head = '%s%s:%s' % ('h' if r['pass'] == 'hard' else '', 'K' + ','.join(map(str, r['ks'])) if r.get('ks')
                        else 'full', r['verdict'])
    if r['verdict'] == 'separated':
        head += '@%d/%d' % (r['K'], r['m'])
    elif r.get('rung'):
        head += '@%d/%d' % tuple(r['rung'])
    tr = ' '.join('%d/%d:%s' % (K, m, v if v != 'cap' else 'cap(%s)' % x) for K, m, v, x in r['tries']
                  if v != 'separated')
    return head + ('[%s]' % tr if tr else '')


RUNS = {
    'pilot': 'main, full ladder, guard 180 s, 32 workers, memcap 2.3 GB: the n=0 p=1 row of every y (84 rows); '
             'wall 361 s; records written by an earlier driver revision, before the `ks` field (read as ks = None, a '
             'full-ladder record)',
    'main': 'main, full ladder, guard 75 s, 32 workers, memcap 2.3 GB, deadline 7,200 s (not reached): the other '
            '2,688 rows, cheapest first (term size); wall 4,829 s; records predate the `ks` field (as pilot)',
    'k5': 'main, per-K jobs K = 5 (m 2..5), guard 40 s, 32 workers, memcap 2.3 GB, deadline 3,600 s (not reached): '
          'the 1,747 rows no record of pilot / main separated; wall 2,074 s',
    'k6': 'main, per-K jobs K = 6 (m 2..5), guard 40 s, 32 workers, memcap 2.3 GB, deadline 3,600 s: the 1,408 rows '
          'no record of pilot / main / k5 separated; wall 1,722 s',
    'hard': 'hard, per-(row, K) jobs K = 4..8 (m 2..5 each), HARD_CAPS, guard 300 s, 10 workers, memcap 8 GB, '
            'deadline 7,500 s (not reached): rows n=0 p=1 of the 43 hard y + n=0 p=2,3 of y00, y14, y17 (49 rows, '
            '245 jobs); wall 6,609 s',
}


def table(paths, p452=P452):
    allr, old = merged(load(paths))
    main = [r for r in allr if r['pass'] == 'main']
    hard = [r for r in allr if r['pass'] == 'hard']
    fmain = final(main)                         # per row, main pass only (full ladder + per-K jobs)
    fall = final(allr)                          # per row, main + hard
    fm = sorted(fmain.values(), key=lambda r: (r['y'], r['n'], r['p']))
    r452, _ = KC.merged(KC.load([p452]))
    by452 = {key(r): r for r in r452}
    seprecs = [r for r in allr if r['verdict'] == 'separated']
    dup = dup_ys()
    L = []
    w = L.append
    w('Stage 453, Task 3: the period-rung census of the engine family -- table of %s' % ', '.join(
        os.path.relpath(p, HERE) for p in paths))
    w('=' * 118)
    w('[checked] = backed by a certificate accepted by stage447_sep.check on the exact pair; [measured] otherwise.')
    w('A timeout / cap / memory / not-run / lost record is a budget stop: UNDECIDED, never a verdict about the pair.')
    w('Duplicate y: %s have term-for-term identical rows (Stage 452 row set): %d y labels = %d distinct y; row'
      % (', '.join('%s = %s' % (y, r) for y, r in sorted(dup.items()) if y != r) or 'none',
         len({r['y'] for r in allr}), distinct({r['y'] for r in allr}, dup)))
    w('  totals stay indexed by the Stage 452 rows (2,772 = 84 x 33).')
    w('records %d (main %d, hard %d); separated records %d, of which checked = True: %d; superseded budget-stop '
      'records %d' % (len(allr), len(main), len(hard), len(seprecs), sum(r.get('checked') is True for r in seprecs),
                      len(old)))
    w('runs (lefford, Python 3.11, poolguard.Pool, maxtasksperchild=1; per-row guard = signal.alarm in the worker;')
    w('  parent backstop: no result for guard + %d s -> pool terminated, rows recorded lost):' % BACKSTOP)
    for tag in sorted({r.get('run') for r in allr}, key=str):
        w('  run %-6s %5d records   %s' % (tag, sum(r.get('run') == tag for r in allr), RUNS.get(tag, '-')))
    w('caps: main %s, hard %s (states, transitions, configurations)' % (list(PR.Caps()), list(HARD_CAPS)))
    w('')
    sep = [r for r in fm if r['verdict'] == 'separated']
    und = [r for r in fm if r['verdict'] != 'separated']
    w('MAIN PASS (PERIOD_LADDER = K 4,5,6 x m 2,3,4,5; a row = its full-ladder record + any per-K records)')
    w('-' * 118)
    w('rows %d (y %d)   separated %d [checked %d]   NOT decided %d [measured]' % (
        len(fm), len({r['y'] for r in fm}), len(sep), sum(r.get('checked') is True for r in sep), len(und)))
    w('  separated by the full ladder %d, by a per-K job %d' % (sum(not r.get('ks') for r in sep),
                                                                sum(bool(r.get('ks')) for r in sep)))
    w('  undecided rows by their full-ladder verdict: %s' % ', '.join(
        '%s %d' % kv for kv in sorted(Counter(r['verdict'] for r in und).items())))
    w('  record verdicts: %s' % ', '.join('%s %s' % ('full' if not k[0] else 'K' + k[0], k[1]) + ' %d' % v
                                          for k, v in sorted(Counter((','.join(map(str, r.get('ks') or [])),
                                                                      r['verdict']) for r in main).items())))
    w('separating rung (K, m) [checked]: %s' % ', '.join(
        '(%d,%d) %d' % (k[0], k[1], v) for k, v in sorted(Counter((r['K'], r['m']) for r in sep).items())))
    w('  separated rows whose K has a smaller K not excluded (a K\' < K never finished every m; least K unknown): %d'
      % sum(bool(r['open_below']) for r in sep))
    if sep:
        w('automaton states at the separating rung: min %d, max %d' % (
            min(r['states'] for r in sep), max(r['states'] for r in sep)))
    w('')
    # residue
    br = [r for r in sep if beyond_residue(r)]
    rm = [(r, residue_merged(r)) for r in allr]
    rm = [(r, x) for r, x in rm if x]
    w('(R) residue classification (R20: residue-distinct mod m iff j != j\' or b != b\' mod m)')
    w('-' * 118)
    w('  beyond residue [checked]: %d separated rows (main) are residue-EQUAL mod their separating m (an observation:'
      % len(br))
    w('    the per-pair rung is finer than the shared value-only automaton); by m: %s' % (
        ', '.join('m=%d %d' % kv for kv in sorted(Counter(r['m'] for r in br).items())) or '-'))
    w('  residue-DISTINCT pairs merged at a rung (K, m) [measured] (the informative failure): %d records, %d (record,'
      ' rung)' % (len(rm), sum(len(x) for _, x in rm)))
    byy = defaultdict(list)
    for r, x in rm:
        byy[(r['pass'], r['y'])].append('%s@%s%s' % (_st(r), ','.join('%d/%d' % k for k in x),
                                                   '' if r['verdict'] != 'separated' else '(sep %d/%d)' % (
                                                       r['K'], r['m'])))
    for (pas, y), xs in sorted(byy.items()):
        w('    %-4s %-6s %3d  %s' % (pas, y, len(xs), ' '.join(xs)))
    if not rm:
        w('    (none)')
    w('    (format: state pair@K/m of each merging rung; "(sep K/m)": the record separated at a later rung)')
    flat, sharp, hi = classify_merges(main)
    w('  classified on the MAIN pass only (merges and separations of main-pass records; the %d hard-pass (record,'
      ' rung)' % sum(len(x) for r, x in rm if r['pass'] == 'hard'))
    w('    listed above are not classified):')
    w('  of the %d main (record, rung): at a K where the same y separates other rows (sharp) %d; at a K where the y'
      % (len(flat), len(sharp)))
    w('    separates nothing (R20\'s "below base K" mode) %d' % (len(flat) - len(sharp)))
    w('  j-only distinct (b == b\' mod m, j != j\' mod m; R20\'s "b-only" mode): all %d, sharp %d' % (
        sum(j_only(r, k[1]) for r, k in flat), sum(j_only(r, k[1]) for r, k in sharp)))
    w('  sharp (record, rung) by y: %s' % (', '.join('%s %d' % kv for kv in sorted(Counter(
        r['y'] for r, _ in sharp).items())) or '-'))
    w('  at a K >= the y\'s K_y (its max separating K, main pass): %d%s' % (len(hi), ''.join(
        ' %s %s@%d/%d' % (r['y'], _st(r), *k) for r, k in hi)))
    w('  beyond-residue separated rows by y: %s' % ', '.join('%s %d' % kv for kv in sorted(Counter(
        r['y'] for r in br).items())))
    w('')
    # per y
    w('(Y) per y, main pass (final rows): rows, separated, Kmin = min separating K, K_y = max over the y\'s rows of')
    w('    each row\'s least separating K within the ladder (K >= 4; "every row separates at some K <= K_y", not "at K_y":')
    w('    separation is not shown monotone in K) ("full" = all 33); open = separated rows with a smaller K not excluded. K_y is the least')
    w('    uniform K for those rows only where open = 0; "<=K" marks an UPPER BOUND (open > 0: K = 4 never finished on')
    w('    some row); Kmin likewise. Then the m-profile and the undecided rows by full-ladder verdict.')
    w('    Duplicate y (identical row terms, inherited from the Stage 452 row set): %s; counts below are over the'
      % (', '.join('%s = %s' % (y, r) for y, r in sorted(dup.items()) if y != r) or 'none'))
    w('    84-y labels, with distinct-y counts in brackets.')
    w('-' * 118)
    prof = {}
    for y in sorted({r['y'] for r in fm}):
        rs = [r for r in fm if r['y'] == y]
        pr = prof[y] = y_profile(rs)
        uv = Counter(r['verdict'] for r in rs if r['verdict'] != 'separated')
        w('  %-6s %2d %2d  Kmin %-4s K_y %-4s %-4s open %-2d m{%s}  %s%s' % (
            y, pr['rows'], pr['sep'], _kfmt(pr['kmin'], pr['kmin_ub']), _kfmt(pr['ky'], pr['ky_ub']),
            'full' if pr['full'] else '', pr['open'],
            ' '.join('%d:%d' % kv for kv in sorted(pr['m'].items())),
            ', '.join('%s %d' % kv for kv in sorted(uv.items())),
            '  (= %s)' % dup[y] if dup.get(y, y) != y else ''))
    full = sorted(y for y, p in prof.items() if p['full'])
    nos = sorted(y for y, p in prof.items() if p['sep'] == 0)

    def kdist(ys):
        return ', '.join('K_y %s: %d' % (_kfmt(k, ub), v) for (ub, k), v in sorted(Counter(
            (prof[y]['ky_ub'], prof[y]['ky']) for y in ys).items())) or '-'
    w('  y with ALL 33 rows separated [checked]: %d [distinct %d]: %s' % (len(full), distinct(full, dup),
                                                                          ' '.join(full) or '-'))
    w('  K_y over the fully separated y (exact where open = 0, "<=" upper bound): %s' % kdist(full))
    w('  K_y over all y with a separated row: %s' % kdist([y for y, p in prof.items() if p['ky']]))
    w('  y with no separated row: %d [distinct %d]: %s' % (len(nos), distinct(nos, dup), ' '.join(nos) or '-'))
    w('')
    # comparison
    fins = list(fall.values())
    new, lost = compare(fins, r452)
    w('(C) comparison with Stage 452 (prototypes/stage452/kcensus_fast.jsonl.gz, the DESC-GF fast lane); 453 = main')
    w('    + hard pass')
    w('-' * 118)
    s453 = sum(r['verdict'] == 'separated' for r in fins)
    both = len({key(r) for r in fins if r['verdict'] == 'separated'} & {k for k, r in by452.items()
                                                                      if r['verdict'] == 'separated'})
    w('  453 separated %d, 452 separated %d, both %d, newly decided by 453 %d, decided by 452 but not 453 %d' % (
        s453, sum(r['verdict'] == 'separated' for r in r452), both, len(new), len(lost)))
    w('  decided by either %d; by neither %d' % (
        s453 + len(lost), sum(1 for k, r in fall.items() if r['verdict'] != 'separated'
                              and by452[k]['verdict'] != 'separated')))
    for title, kk in (('newly decided (453 separated, 452 not)', new), ('decided by 452, NOT by 453', lost)):
        w('  %s: %d rows, by y (state pair[453: K/m, or full-ladder verdict]):' % (title, len(kk)))
        g = defaultdict(list)
        for k in kk:
            r = fall[k]
            g[r['y']].append('%s[%s]' % (_st(r), '%d/%d' % (r['K'], r['m']) if r['verdict'] == 'separated'
                                         else r['verdict']))
        for y in sorted(g):
            w('    %-6s %2d  %s' % (y, len(g[y]), ' '.join(g[y])))
        if not kk:
            w('    (none)')
    w('')
    # hard pass
    w('(H) HARD-y PASS: per-(row, K) jobs, HARD_LADDER K 4..8 x m 2..5, caps %s; %d records, rows of y %s' % (
        list(HARD_CAPS), len(hard), ' '.join(sorted({r['y'] for r in hard})) or '-'))
    w('-' * 118)
    hy = {r['y'] for r in hard}
    w('  sample: the n=0 p=1 row (1.1~0.1) of each hard y; n=0 p=1,2,3 for y00, y14, y17; %d hard y [distinct %d]'
      % (len(hy), distinct(hy, dup)))
    w('  record verdicts [measured]: %s; separated with a checked certificate [checked]: %d' % (
        ', '.join('%s %d' % kv for kv in sorted(Counter(r['verdict'] for r in hard).items())) or '-',
        sum(r['verdict'] == 'separated' and r.get('checked') is True for r in hard)))
    hk = defaultdict(dict)
    for r in hard:
        hk[(r['y'], r['n'], r['p'], _st(r))][r['ks'][0] if r.get('ks') else 0] = r
    w('  per row: K -> verdict@rung (sep K/m | timeout at the running rung | cap(reason)) [finished rungs]')
    for (y, n, p, st), d in sorted(hk.items()):
        w('  %-6s n=%d p=%d %s' % (y, n, p, st))
        for K in sorted(d):
            w('      %s  (%.0f s)' % (_job(d[K]), d[K]['sec']))
    w('  rows of the hard sample separated at some K [checked]: %d of %d' % (
        sum(any(r['verdict'] == 'separated' for r in d.values()) for d in hk.values()), len(hk)))
    w('  (no obstruction is claimed: a cap / timeout is a budget stop, not a verdict)')
    w('')
    # budget
    w('(B) main-pass rows NOT separated [measured] (%d): row | records (full / K..: verdict@rung [finished rungs])'
      % len(und))
    w('-' * 118)
    for r in und:
        w('  %-28s | %s' % (_row(r), ' | '.join(_job(j) for j in r['jobs'])))
    w('')
    w('(T) all main-pass rows: y n p pair verdict K m open-below states sec(of the deciding record)')
    w('-' * 118)
    for r in fm:
        w('  %-6s %2d %d %s %-9s %-2s %-2s %-5s %-7s %s' % (
            r['y'], r['n'], r['p'], _st(r), r['verdict'], r['K'] or '-', r['m'] or '-',
            ','.join(map(str, r.get('open_below') or [])) or '-', r['states'] or '-', r['sec']))
    return '\n'.join(L) + '\n'


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 5 and argv[2] in LADDERS:
        kw, rest, i = {}, argv[5:], 0
        while i < len(rest):
            o, v = rest[i], rest[i + 1]
            if o == '--only':
                kw['only'] = set(v.split(','))
            elif o in ('--sample', '--deadline', '--sample-hard'):
                kw[o[2:].replace('-', '_')] = int(v)
            elif o == '--ks':
                kw['ks'] = [int(k) for k in v.split(',')]
            elif o == '--memcap':
                kw['memcap'] = float(v)
            elif o in ('--retry', '--hardfrom', '--skip', '--undecided'):
                kw[o[2:]] = v.split(',')
            else:
                raise SystemExit('unknown option %r' % o)
            i += 2
        run(argv[1], argv[2], int(argv[3]), int(argv[4]), **kw)
    elif argv and argv[0] == 'collect' and len(argv) >= 3:
        collect(argv[1], argv[2:])
    elif argv and argv[0] == 'table' and len(argv) >= 2:
        sys.stdout.write(table(argv[1:]))
    else:
        raise SystemExit('usage: run OUT main|hard GUARD W [options] | collect OUT RUN=FILE... | table REC...')


if __name__ == '__main__':
    main(sys.argv[1:])
