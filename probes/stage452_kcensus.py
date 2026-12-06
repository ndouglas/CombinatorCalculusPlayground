# Stage 452, Task 2: the K census of the engine family (docs/superpowers/specs/2026-12-06-kfast-design.md, Goal 3).
#
# Rows: probes/prototypes/stage452/engine.txt (n = 0..4) + engine_ext.txt (n = 5..10; stage452_sets `write engine-ext`),
# p = 1..3, s0 = (1,1), every kernel y (stage452_sets.kernel_ys, 84 y): saw2E y (saw2St s0 n) vs saw2E y (saw2St s0
# (n+p)), non-convertible by Theorem S' (Sawtooth2.saw2_no_recurrence, label `[kernel]`). 84 x 33 = 2,772 rows; every
# state has b <= 4.
#
# Per row (mode 'fast'): the fast lane of stage452_fast, i.e. fast_pass(t, u, B, done) for B = 1..R with one shared
# `done` -- verbatim the fast pass of desc_gf_fast_dovetail's round B (tested equal on a sample). The record keeps every
# round's tries. The separating K is the FIRST separating K in the lane's scan order; it is the least separating K
# unless a smaller rung stayed capped in every round (`min_open` lists those K). The fast-lane round `fast_round` is
# the round of the fast pass that separates. The full dovetail (desc_gf_fast_dovetail) separates at a round <=
# fast_round (equal when fast_round = 1; for fast_round >= 2, desc_gf at an earlier round could in principle separate
# first). Mode 'desc' measures that: it ran locally on 194 of the 273 rows with fast_round >= 2 (DESC_RUN; stopped
# for budget), and the .out marks the dovetail round of the others as an upper bound only.
# Every 'separated' record has passed stage447_sep.check on the original pair inside fast_pass (it raises
# AssertionError otherwise; checked = True); with KCENSUS_RECHECK=1 the certificate is also rebuilt from JSON and
# re-checked by stage449_desc.recheck ('rechecked'). A per-row wall-clock guard (signal.alarm) and a run deadline stop
# a row: verdict 'timeout' / 'not-run', UNDECIDED. A worker over its memory cap (poolguard): 'memory', UNDECIDED. The
# guard and caps decide only WHETHER a verdict is recorded, never which one.
# Record (JSONL): {set, i, label, y, n, p, a: [j, b], b: [j, b], size, verdict, fast_round, fast_K, states, min_open,
#   rounds: [[B, tries, sec]...], checked, sec, run}; 'sec' is reported only.
# Committed records: prototypes/stage452/kcensus_fast.jsonl.gz = the lefford runs concatenated in run order (`collect`);
# a later record supersedes an earlier one ONLY if the earlier was a budget stop ('timeout' / 'not-run'), see merged().
#
# CLI (from probes/):
#   run OUT fast|desc R GUARD W [--sets A,B] [--only Y,..] [--start N --count N] [--memcap GB] [--bmin B] [--bmax B]
#       [--skip REC,..] [--retry REC,..] [--deadline SEC] [--fast REC]
#                     census -> JSONL (W <= 32 poolguard workers; --retry: only rows whose record is a budget stop)
#   collect OUT RUN=FILE ...                 the committed records (gzip, mtime 0), each record tagged with its run
#   table REC...                             the .out text (stdout) from records
import gzip
import json
import os
import re
import signal
import sys
import time
from collections import Counter, defaultdict

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage452_fast as F
import stage452_sets as T

HERE = os.path.dirname(os.path.abspath(__file__))
PROTO = os.path.join(HERE, 'prototypes', 'stage452')
SETS = ('prototypes/stage452/engine.txt', 'prototypes/stage452/engine_ext.txt')
RECHECK = os.environ.get('KCENSUS_RECHECK') == '1'   # also stage449_desc.recheck every fast certificate (JSON)
LAB = re.compile(r'K-recur:(\w+);s0=\(1,1\);n=(\d+);p=(\d+);(\d+)\.(\d+)~(\d+)\.(\d+):saw2_no_recurrence')


class Guard(Exception):
    pass


def _alarm(signum, frame):
    raise Guard()


def parse_label(lab):
    m = LAB.match(lab)
    if not m:
        raise ValueError('not an engine label: %r' % lab)
    y, n, p, j1, b1, j2, b2 = m.groups()
    return y, int(n), int(p), [int(j1), int(b1)], [int(j2), int(b2)]


def rows(sets=SETS):
    out = []
    for s in sets:
        for i, (a, b, lab) in enumerate(P.read_set(os.path.join(HERE, s))):
            out.append((s, i, a, b, lab))
    return out


def _guarded(guard, fn):
    """fn() under a wall-clock guard of `guard` seconds; (value, False) or (None, True) if the guard fired"""
    if guard:
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(guard)
    try:
        return fn(), False
    except Guard:
        return None, True
    finally:
        if guard:
            signal.alarm(0)


def fast_rounds(t, u, R, rounds):
    """stage452_fast.fast_pass(t, u, B, done) for B = 1..R with one shared `done` (the fast pass of
    desc_gf_fast_dovetail's round B, verbatim); appends [B, tries, sec] to `rounds`; (B, GFResult) of the first
    separation, else (R, last result)"""
    done = set()
    g = None
    for B in range(1, R + 1):
        t0 = time.time()
        g = F.fast_pass(t, u, B, done)                   # checks its certificate (stage447_sep.check) or raises
        rounds.append([B, g.stats['tries'], round(time.time() - t0, 1)])      # sec: reported only
        if g.verdict == 'separated':
            return B, g
    return R, g


def desc_rounds(t, u, Bs, out):
    """stage450_gf.desc_gf(t, u, bounds_for(B)) for B in Bs (the other half of each dovetail round); appends
    [B, verdict, sec] to `out`; the first separating (B, Result), else (None, None)"""
    for B in Bs:
        t0 = time.time()
        r = G.desc_gf(t, u, G.bounds_for(B))
        out.append([B, r.label(), round(time.time() - t0, 1)])
        if r.verdict == 'separated':
            return B, r
        if r.verdict == 'convertible':                   # impossible on a [kernel] non-convertible row
            raise AssertionError('desc_gf joined a Theorem S\' row')
    return None, None


def min_open(rounds, K):
    """the K' < K never finished (capped in every round that ran it): separation at K' is not excluded"""
    fin = {k for _, tr, _ in rounds for k, why, *_ in tr if why in ('same-state', 'merged')}
    return [k for k in range(K) if k not in fin]


def fast_cert(g, t, u):
    """the stage449_desc certificate desc_gf_fast builds from a fast-pass separation"""
    return D.Cert(P.show(t), P.show(u), 'separated', (), D._leaf_record(g.cert, 'GF-root', 0), None)


def _base(s, i, lab, t, u):
    y, n, p, sa, sb = parse_label(lab)
    return {'set': s, 'i': i, 'label': lab, 'y': y, 'n': n, 'p': p, 'a': sa, 'b': sb, 'size': [P.size(t), P.size(u)]}


def task_fast(job):
    """mode 'fast': the fast lane alone, rounds 1..R; guard = min(GUARD, time to the run's deadline)"""
    s, i, a, b, lab, R, guard, deadline = job
    t, u = P.parse(a), P.parse(b)
    rec = _base(s, i, lab, t, u)
    if deadline is not None:
        left = int(deadline - time.time())
        if left < 30:
            rec.update(verdict='not-run', fast_round=0, rounds=[], sec=0.0)
            return rec
        guard = min(guard, left) if guard else left
    rounds = []
    t0 = time.time()
    try:
        res, fired = _guarded(guard, lambda: fast_rounds(t, u, R, rounds))
    except MemoryError as e:
        rec.update(verdict='memory', fast_round=len(rounds), rounds=rounds, err=str(e)[:200],
                   sec=round(time.time() - t0, 2))
        return rec
    rec['rounds'] = rounds
    if fired:
        rec.update(verdict='timeout', fast_round=len(rounds), guard=guard)
    else:
        B, g = res
        if g.verdict == 'separated':
            # fast_pass returned only after stage447_sep.check accepted g.cert on (t, u) (it raises otherwise)
            rec.update(verdict='separated', fast_round=B, fast_K=g.stats['K'], states=g.stats['states'],
                       min_open=min_open(rounds, g.stats['K']), checked=True)
            if RECHECK:
                rec['rechecked'] = D.recheck(fast_cert(g, t, u).to_json(), t, u)
                if rec['rechecked'] is not True:
                    raise AssertionError('row %s %d: certificate rejected by stage449_desc.recheck' % (s, i))
        else:
            rec.update(verdict='undecided(%s)' % ','.join(g.bounds_hit), fast_round=B)
    rec['sec'] = round(time.time() - t0, 2)              # reported only; no verdict depends on it
    return rec


def task_desc(job):
    """mode 'desc': desc_gf at rounds Bs (the rounds before the fast lane's separating round)"""
    s, i, a, b, lab, Bs, guard, _ = job
    t, u = P.parse(a), P.parse(b)
    rec = _base(s, i, lab, t, u)
    rec['desc_rounds'] = out = []
    t0 = time.time()
    try:
        res, fired = _guarded(guard, lambda: desc_rounds(t, u, Bs, out))
    except MemoryError as e:
        res, fired = None, False
        rec['err'] = 'memory: ' + str(e)[:200]
    if fired:
        rec['guard'] = guard
    rec['desc_complete'] = not fired and 'err' not in rec   # every round in Bs ran, or one separated
    if res is not None and res[0] is not None:
        B, r = res
        rec.update(desc_sep_round=B, leaf_level=r.stats.get('leaf_level'), states=r.stats.get('states'),
                   checked=D.recheck(r.cert.to_json(), t, u))
        if rec['checked'] is not True:
            raise AssertionError('row %s %d: separated without a checked certificate' % (s, i))
    rec['sec'] = round(time.time() - t0, 2)
    return rec


def maxb(lab):
    _, _, _, sa, sb = parse_label(lab)
    return max(sa[1], sb[1])


def run(outp, mode, R, guard, W, sets=SETS, only=None, start=0, count=None, memcap=2.5, fast=None, skip=None,
        bmin=0, bmax=99, deadline=None, retry=None):
    rs = rows(sets)
    if only:
        rs = [x for x in rs if parse_label(x[4])[0] in only]
    rs = [x for x in rs if bmin <= maxb(x[4]) <= bmax]
    if skip:
        done = {(r['set'], r['i']) for r in load(skip)}
        rs = [x for x in rs if (x[0], x[1]) not in done]
    good = set()
    if retry:                                            # only the rows whose current record is a budget stop
        cur, _ = merged(load(retry))
        again = {(r['set'], r['i']) for r in cur if r['verdict'] in RETRY}
        rs = [x for x in rs if (x[0], x[1]) in again]
        good = {r['y'] for r in cur if r['verdict'] == 'separated'}   # retry first the y with a measured K
    rs = rs[start:] if count is None else rs[start:start + count]
    dl = None if deadline is None else time.time() + deadline
    if mode == 'fast':
        fn, jobs = task_fast, [(s, i, a, b, lab, R, guard, dl) for s, i, a, b, lab in rs]
    else:                                                # desc: rows the fast lane separated at round >= 2,
        fr = {(r['set'], r['i']): r for r in merged(load(fast))[0]}      # desc_gf at rounds 1 .. fast_round - 1
        fn, jobs = task_desc, []
        for s, i, a, b, lab in rs:
            r = fr.get((s, i))
            if r is not None and r['verdict'] == 'separated' and r['fast_round'] >= 2:
                jobs.append((s, i, a, b, lab, list(range(1, r['fast_round'])), guard, dl))
    # cheapest first (largest b, then term size): under a deadline the unfinished rows are the costliest
    jobs.sort(key=lambda j: (retry is not None and parse_label(j[4])[0] not in good, maxb(j[4]),
                             len(j[2]) + len(j[3]), j[0], j[1]))
    pool = None
    if W <= 1:
        it = map(fn, jobs)
    else:
        from poolguard import Pool
        # one task per worker: a worker that tripped the memory cap is never handed another task
        pool = Pool(min(W, 32), mem_cap=int(memcap * 2**30), maxtasksperchild=1)
        it = pool.imap_unordered(fn, jobs)
    try:
        with open(outp, 'w') as f:
            for rec in it:
                f.write(json.dumps(rec, sort_keys=True) + '\n')
                f.flush()
                print(rec['y'], rec['n'], rec['p'], rec.get('verdict'), rec.get('fast_round'), rec.get('fast_K'),
                      rec.get('desc_sep_round'), rec.get('states'), rec['sec'], flush=True)
    except BaseException:
        if pool is not None:
            pool.terminate()                             # never join workers on an error / SIGTERM
            pool = None
        raise
    finally:
        if pool is not None:
            pool.close()
            pool.join()


# --- records ----------------------------------------------------------------------------------------------------------
RUNS = (  # the lefford runs whose records are committed (run tag: R, per-row guard s, workers, memory cap GB, scope)
    ('pilot', 'R 5, guard 2400, 24 workers, cap 3.0, y29 n = 9..10 + y37 n = 5..10 (24 rows); + stage449_desc.recheck'),
    ('A', 'R 5, guard 1800, 19 workers, cap 2.4, b >= 3 rows (stopped after 14 rows: a driver fix)'),
    ('1', 'R 4, guard 1500, 19 workers, cap 2.4, 57 y (stopped: throughput)'),
    ('2', 'R 4, guard 1500, 13 workers, cap 2.4, the other 27 y (stopped: throughput)'),
    ('3', 'R 4, guard 300, 32 workers, cap 2.4, all remaining rows (stopped: throughput)'),
    ('4', 'R 4, guard 150, 32 workers, cap 2.4, all remaining rows, cheapest first (max b, then size); completed'),
    ('5', 'R 4, guard 600 (30 rows cut shorter by the deadline), 32 workers, cap 2.4, RETRY of the budget-stopped'
          ' rows, y with a measured K first, then max b, size; deadline 3,900 s (rows not started by then: not-run)'),
)
DESC_RUN = ('local (laptop), single process, one invocation per y under memguard 3000 MB + timeout 900 s, guard 60 s '
            'per row, the rows of runs pilot..4 with fast round >= 2; stopped (budget) after 30 of their 37 y')
RETRY = ('timeout', 'not-run')                           # verdicts a later run may supersede (budget, not outcome)


def load(paths):
    recs = []
    for path in paths:
        f = gzip.open(path, 'rt') if path.endswith('.gz') else open(path)
        with f:
            recs += [json.loads(x) for x in f if x.strip()]
    return recs


def merged(recs):
    """one record per row, in record order: a later record replaces an earlier one only if the earlier verdict is
    'timeout' / 'not-run' (a budget stop, re-run with a larger budget); anything else is a duplicate (ValueError).
    Returns (rows sorted by y, n, p; the superseded records)."""
    cur, old = {}, []
    for r in recs:
        k = (r['set'], r['i'])
        if k in cur:
            if cur[k]['verdict'] not in RETRY:
                raise ValueError('row %s %d recorded twice (first verdict %s)' % (k[0], k[1], cur[k]['verdict']))
            old.append(cur[k])
        cur[k] = r
    return sorted(cur.values(), key=lambda r: (r['y'], r['n'], r['p'])), old


def collect(outp, specs):
    """the committed records: RUN=FILE ... concatenated in the given order, each record tagged with its run"""
    with gzip.GzipFile(outp, 'wb', mtime=0, compresslevel=9) as g:
        for spec in specs:
            run, path = spec.split('=', 1)
            for r in load([path]):
                r['run'] = run
                g.write((json.dumps(r, sort_keys=True) + '\n').encode())


def decided(r):
    return r['verdict'] == 'separated'


def _st(r):
    return '%d.%d~%d.%d' % (*r['a'], *r['b'])


def dovetail_round(r, d):
    """the round at which desc_gf_fast_dovetail decides a fast-separated row r, given its desc record d (or None):
    (round, how) with how 'fast' (exact), 'desc' (desc_gf separated first, exact) or '<=' (an upper bound only)"""
    if r['fast_round'] == 1:
        return 1, 'fast'
    if d is None or not d['desc_complete']:
        return r['fast_round'], '<='
    if d.get('desc_sep_round') is not None:
        return d['desc_sep_round'], 'desc'
    return r['fast_round'], 'fast'


def table(paths):
    allr = load(paths)
    desc = {(r['set'], r['i']): r for r in allr if 'desc_rounds' in r}
    if len(desc) != sum('desc_rounds' in r for r in allr):
        raise ValueError('a row has two desc records')
    recs, old = merged([r for r in allr if 'desc_rounds' not in r])
    L = []
    w = L.append
    sep = [r for r in recs if decided(r)]
    und = [r for r in recs if not decided(r)]
    w('Stage 452, Task 2: the K census of the engine family -- table of %s' % ', '.join(
        os.path.relpath(p, HERE) for p in paths))
    w('=' * 118)
    w('rows %d (y %d)   separated %d (certificate checked %d)   NOT decided %d   superseded budget-stop records %d' % (
        len(recs), len({r['y'] for r in recs}), len(sep), sum(r.get('checked') is True for r in sep), len(und),
        len(old)))
    w('verdicts: %s' % ', '.join('%s %d' % kv for kv in sorted(Counter(r['verdict'] for r in recs).items())))
    w('runs (all lefford, Python 3.11, poolguard.Pool; a stopped run keeps the rows it finished, the rest re-ran '
      'later):')
    for run, what in RUNS:
        w('  run %-5s %4d final records   %s' % (run, sum(r["run"] == run for r in recs), what))
    rk = Counter((r['fast_round'], r['fast_K']) for r in sep)
    w('fast-lane round x first separating K: %s' % ', '.join('B%d/K%d %d' % (k[0], k[1], v)
                                                             for k, v in sorted(rk.items())))
    w('separated rows with a smaller K not excluded (a rung below K capped in every round): %d' % sum(
        bool(r['min_open']) for r in sep))
    if sep:
        w('states at the separating K: min %d, max %d' % (min(r['states'] for r in sep), max(r['states'] for r in sep)))
    dv = Counter(dovetail_round(r, desc.get((r['set'], r['i']))) for r in sep)
    w('desc_gf_fast_dovetail round of the separated rows (fast: the fast pass decides it; desc: desc_gf separates at')
    w('  an earlier round; <=: desc_gf at the earlier rounds not run / not completed within its guard: upper bound):')
    w('  %s' % ', '.join('round %s%d (%s) %d' % ('<=' if h == '<=' else '', B, h, v)
                         for (B, h), v in sorted(dv.items())))
    w('  desc records: %d (rows with fast round >= 2: %d); run: %s' % (
        len(desc), sum(r['fast_round'] >= 2 for r in sep), DESC_RUN))
    w('  desc_gf separated first on %d rows' % sum(d.get('desc_sep_round') is not None for d in desc.values()))
    w('')
    for line in law_report(recs):
        w(line)
    w('')
    w('(Y) per y: rows, separated, K by state pair (a~b:K; "-" not decided; "K*" a smaller K is not excluded:')
    w('    a rung below K stayed capped, see min_open)')
    w('-' * 118)
    for y in sorted({r['y'] for r in recs}):
        rs = [r for r in recs if r['y'] == y]
        w('  %-6s %2d %2d  %s' % (y, len(rs), sum(map(decided, rs)), ' '.join(
            '%s:%s' % (_st(r), ('%d%s' % (r['fast_K'], '*' if r['min_open'] else '')) if decided(r) else '-')
            for r in rs)))
    w('')
    w('(U) rows NOT decided within the budget (all %d listed): y, n, p, states, verdict, rounds finished, guard (s),'
      % len(und))
    w('    run; a not-run row was stopped by its guard in an earlier run (shown) and not reached by the retry run 5')
    w('-' * 118)
    prev = {}                                            # the latest superseded (budget-stop) record of each row
    for o in old:
        prev[(o['set'], o['i'])] = o
    for r in und:
        o = prev.get((r['set'], r['i']))
        was = '' if o is None else '  (before: %s, rounds %s, guard %s, run %s)' % (
            o['verdict'], o['fast_round'], o.get('guard', '-'), o['run'])
        w('  %-6s n=%-2d p=%d %s  %-40s rounds %s  guard %s  run %s%s' % (
            r['y'], r['n'], r['p'], _st(r), r['verdict'], r['fast_round'], r.get('guard', '-'), r['run'], was))
    if not und:
        w('  (none)')
    w('')
    w('(T) all rows: y n p a~b verdict fast-round K states min_open dovetail-round run')
    w('-' * 118)
    for r in recs:
        dv = '-'
        if decided(r):
            B, h = dovetail_round(r, desc.get((r['set'], r['i'])))
            dv = '%s%d' % ('<=' if h == '<=' else '', B)
        w('  %-6s %2d %d %s %-10s %s %-4s %-7s %-6s %-4s %s' % (
            r['y'], r['n'], r['p'], _st(r), r['verdict'].split('(')[0], r['fast_round'], r.get('fast_K', '-'),
            r.get('states', '-'), ','.join(map(str, r.get('min_open') or [])) or '-', dv, r['run']))
    return '\n'.join(L) + '\n'


def base_law(a, b):
    """the candidate K law in the stream coordinates of a pair: a = (j1, b1) earlier, b = (j2, b2) later, p steps apart.
    same tooth (b1 == b2): K = b1 + 5 - p;  next tooth (b2 == b1 + 1): K = 4.  None outside these two shapes."""
    (j1, b1), (j2, b2) = a, b
    if b1 == b2:
        return b1 + 5 - (j1 - j2)
    if b2 == b1 + 1:
        return 4
    return None


def law_ok(r):
    """the law is consistent with a separated row: law K == recorded K, or (if a smaller rung stayed capped) law K is
    one of the not-excluded K below it"""
    L = base_law(r['a'], r['b'])
    return L == r['fast_K'] or L in (r['min_open'] or [])


def _shape(r):
    return 'same' if r['a'][1] == r['b'][1] else 'next'


def law_report(recs):
    sep = [r for r in recs if decided(r)]
    out = ['(L) K law (fit on the separated rows; the recorded K is the first separating K in the lane\'s scan order)',
           '-' * 118,
           '  candidate: same tooth (b1 = b2 = b): K = b + 5 - p;  next tooth (b2 = b1 + 1): K = 4',
           '  fits %d / %d separated rows (same tooth %d / %d, next tooth %d / %d)' % (
               sum(map(law_ok, sep)), len(sep),
               sum(law_ok(r) for r in sep if _shape(r) == 'same'), sum(_shape(r) == 'same' for r in sep),
               sum(law_ok(r) for r in sep if _shape(r) == 'next'), sum(_shape(r) == 'next' for r in sep))]
    # per y: the deviation K - law on each separated row
    dev = defaultdict(dict)                              # per y: K - law on each separated row NOT consistent with it
    for r in sep:
        dev[r['y']][_st(r)] = 0 if law_ok(r) else r['fast_K'] - base_law(r['a'], r['b'])
    vague = [r for r in sep if law_ok(r) and r['fast_K'] != base_law(r['a'], r['b'])]
    vy = {r['y'] for r in vague}
    fit = sorted(y for y, d in dev.items() if all(v == 0 for v in d.values()))
    exact = [y for y in fit if y not in vy]              # every separated row has recorded K == law K
    out.append('  of the fitting rows, %d fit only because the law\'s K stayed capped (in min_open): %s' % (
        len(vague), ', '.join(sorted('%s %s' % (r['y'], _st(r)) for r in vague)) or '-'))
    out.append('  y with every separated row EXACTLY on the law (recorded K = law K): %d of %d y with a separated row;'
               % (len(exact), len(dev)))
    out.append('  as y(separated rows of 33):')
    out.append('    %s' % ' '.join('%s(%d)' % (y, len(dev[y])) for y in exact))
    out.append('  y consistent with the law only through min_open (some recorded K > law K, law K capped): %s' % (
        ' '.join('%s(%d)' % (y, len(dev[y])) for y in fit if y in vy) or '(none)'))
    out.append('  y with all 33 rows separated AND on the law: %s' % (
        ' '.join(y for y in exact if len(dev[y]) == 33) or '(none)'))
    sig = defaultdict(list)
    for y, d in dev.items():
        if y not in fit:                                 # fit = exact + the min_open-only y, listed above
            sig[' '.join('%s%+d' % (k, v) for k, v in sorted(d.items()) if v)].append(y)
    out.append('  y off the law, grouped by deviation signature, built from SEPARATED rows only (state pair, K - law;')
    out.append('  rows on the law and rows not decided omitted); each y as name(leaves of y, q of its Layer2Round')
    out.append('  instance, separated rows of 33):')
    feat = {k.name: (P.size(k.term), k.q) for k in T.kernel_ys()}
    for k, ys in sorted(sig.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        out.append('    [%s]' % ' '.join('%s(%d,%d,%d)' % (y, *feat[y], len(dev[y])) for y in sorted(ys)))
        out.append('        %s' % k)
    out.append('  y on the law: leaves %s; q %s' % (
        sorted(Counter(feat[y][0] for y in exact).items()), sorted(Counter(feat[y][1] for y in exact).items())))
    nd = sorted({r['y'] for r in recs} - set(dev))
    out.append('  y with no separated row (no K measured): %s' % (' '.join(nd) or '(none)'))
    return out


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 6 and argv[2] in ('fast', 'desc'):
        kw, rest, i = {}, argv[6:], 0
        while i < len(rest):
            if rest[i] == '--sets':
                kw['sets'] = tuple(rest[i + 1].split(','))
            elif rest[i] == '--only':
                kw['only'] = set(rest[i + 1].split(','))
            elif rest[i] in ('--start', '--count'):
                kw[rest[i][2:]] = int(rest[i + 1])
            elif rest[i] in ('--fast', '--skip', '--retry'):
                kw[rest[i][2:]] = rest[i + 1].split(',')
            elif rest[i] in ('--bmin', '--bmax', '--deadline'):
                kw[rest[i][2:]] = int(rest[i + 1])
            elif rest[i] == '--memcap':
                kw['memcap'] = float(rest[i + 1])
            else:
                raise SystemExit('unknown option %r' % rest[i])
            i += 2
        run(argv[1], argv[2], int(argv[3]), int(argv[4]), int(argv[5]), **kw)
    elif argv and argv[0] == 'collect' and len(argv) >= 3:
        collect(argv[1], argv[2:])
    elif argv and argv[0] == 'table' and len(argv) >= 2:
        sys.stdout.write(table(argv[1:]))
    else:
        raise SystemExit('usage: run OUT fast|desc R GUARD W [options, see the header] | collect OUT RUN=FILE... | '
                         'table REC...')


if __name__ == '__main__':
    main(sys.argv[1:])
