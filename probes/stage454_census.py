# Stage 454, Task 2: the two-lane census of the open engine rows (docs/superpowers/specs/2026-12-06-fast-completion-design.md,
# Goal 2; schedule: docs/rta97-r21-recon-2026-12-06.md section 4, controller ruling).
#
# Rows: stage452_kcensus.rows(), 84 kernel y x 33 = 2,772 engine-state pairs (non-convertible by Theorem S', [kernel]).
# OPEN rows = the rows separated by neither the Stage 452 records (prototypes/stage452/kcensus_fast.jsonl.gz, merged
# per stage452_kcensus.merged) nor the Stage 453 records (prototypes/stage453/census.jsonl.gz, read per
# stage453_census.final), nor an earlier Stage 454 record passed with --prior.
#
# Passes (each a job per open row, cheapest first by term size; nothing reimplemented):
#   A    lane A, the Stage 452 (0,K) fast lane: stage452_kcensus.fast_rounds(t, u, R=4) (stage452_fast.fast_pass for
#        B = 1..4 with one shared `done`, the exact lane of the Stage 452 census), on the open rows of the y that lane
#        separated some row of in the Stage 452 records.
#   B42  lane B, the period rung stage453_period.period_separate at (K, m) = (4, 2), on the open rows of sparse /
#        medium y (R21 section 1 classes; an unclassified y is treated as sparse).
#   B52  lane B at (5, 2) on the sparse / medium rows still open after B42.
#   B52d lane B at (5, 2), one pass, on the open rows of dense / configuration-explosion y.
#   B43, B53 (fix round 1, controller ruling) lane B at (4, 3), then (5, 3) on the rows B43 left open, on the open
#        sparse / medium rows whose two states are residue-EQUAL mod 2 (R20: the m = 2 rungs merge them).
# Both lanes run the Stage 454 fast code (stage447_sep: indexed completion, bitset reach, indexed check).
#   * 'separated': the lane returns it only after stage447_sep.check accepted the certificate on the exact pair; this
#     driver checks the certificate AGAIN (stage447_sep.check on the original t, u) and records checked = True / False.
#   * Budget stops (UNDECIDED): 'timeout' (per-row guard, signal.alarm in the worker; `rung` = the running rung or fast
#     round), 'memory' (poolguard per-worker cap), 'not-run' (pass deadline), 'lost' (parent backstop). Lane A's
#     'undecided(fast_K,...)' and lane B's 'merged' / 'cap' / 'same' are finished non-separations (not verdicts about
#     non-separability either: the rows are [kernel] non-convertible).
#
# Record (JSONL): stage452_kcensus._base {set, i, label, y, n, p, a, b, size} + {pass, lane, cls, verdict, K, m, states,
#   tries (B: [[K, m, verdict, states-or-reason]]), rounds (A: [[B, tries, sec]]), fast_round, rung, guard, checked,
#   sec, run}; sec is reported only.
#
# CLI (from probes/):
#   run OUT PASS GUARD W [--memcap GB] [--deadline SEC] [--prior REC,..] [--only Y,..] [--alane yes|no]
#       PASS A | B42 | B52 | B52d | B43 | B53; --prior: Stage 454 records whose separations close rows (and, for B52, the rows B42
#       ran on); --alane yes|no: only rows of y in / not in lane A's y set
#   plan [REC..]                            counts of the jobs each pass would get (no run)
#   collect OUT RUN=FILE ...                the committed records (gzip, mtime 0), each tagged with its run
#   table REC...                            the .out text (stdout)
import gzip
import json
import os
import signal
import sys
import time
from collections import Counter, defaultdict

import stage447_sep as P
import stage452_kcensus as KC
import stage453_census as C3
import stage453_period as PR

HERE = os.path.dirname(os.path.abspath(__file__))
P452 = os.path.join(HERE, 'prototypes', 'stage452', 'kcensus_fast.jsonl.gz')
P453 = os.path.join(HERE, 'prototypes', 'stage453', 'census.jsonl.gz')
R_A = 4                                         # lane A rounds, as the Stage 452 census (runs 1..5)
BACKSTOP = 600
BUDGET = C3.BUDGET                              # ('timeout', 'memory', 'not-run', 'lost')
PASSES = {'A': ('A', None), 'B42': ('B', [(4, 2)]), 'B52': ('B', [(5, 2)]), 'B52d': ('B', [(5, 2)]),
          'B43': ('B', [(4, 3)]), 'B53': ('B', [(5, 3)])}
M3 = ('B43', 'B53')                             # fix round 1 (controller ruling): m = 3 on residue-equal-mod-2 rows

# R21 section 1 classes (the (4,2) survey; holdY = y19, compY = y04 term-for-term); anything else: sparse (default)
DENSE = ('holdY', 'y19', 'y00', 'y02', 'y21', 'y26', 'y27', 'yL00', 'yS00', 'yS01', 'yS03', 'yU12')
EXPLOSION = ('compY', 'y04', 'y10', 'y14', 'y17', 'y22', 'yL03', 'yT01', 'yX01', 'yX02')
MEDIUM = ('y20', 'yX00', 'yT00', 'yC03', 'yT02')
SPARSE = ('y08', 'y11', 'y28', 'yC02', 'yL01', 'yL02', 'yS02', 'yS06')


def ycls(y):
    if y in DENSE:
        return 'dense'
    if y in EXPLOSION:
        return 'explosion'
    if y in MEDIUM:
        return 'medium'
    return 'sparse' if y in SPARSE else 'sparse(default)'


def res2eq(lab):
    """the row's two engine states (j, b), (j', b') are residue-EQUAL mod 2 (R20: the m = 2 rungs merge them)"""
    _, _, _, a, b = KC.parse_label(lab)
    return not C3.residue_distinct(a, b, 2)


def heavy(y):
    """dense / configuration-explosion: the one-pass (5,2) class"""
    return ycls(y) in ('dense', 'explosion')


# --- the prior records ------------------------------------------------------------------------------------------------
def key(r):
    return (r['set'], r['i'])


def sep452(r452):
    """the rows separated by the Stage 452 records (one record per row, stage452_kcensus.merged)"""
    return {key(r) for r in r452 if r['verdict'] == 'separated'}


def sep453(r453):
    """the rows separated by the Stage 453 records (any pass / job, stage453_census.final)"""
    return {k for k, r in C3.final(C3.merged(r453)[0]).items() if r['verdict'] == 'separated'}


def lane_a_ys(r452):
    """the y the Stage 452 lane separated some row of"""
    return {r['y'] for r in r452 if r['verdict'] == 'separated'}


def merged(recs):
    """one record per (pass, row); a later record supersedes an earlier budget stop only (stage453_census.merged)"""
    return C3.merged(recs)


def sep454(recs):
    return {key(r) for r in recs if r['verdict'] == 'separated' and r.get('checked') is True}


def open_keys(rows, s452, s453, s454=()):
    """the rows separated by none of the record sets"""
    done = set(s452) | set(s453) | set(s454)
    return [x for x in rows if (x[0], x[1]) not in done]


def load_prior(p452=P452, p453=P453):
    r452, _ = KC.merged(KC.load([p452]))
    r453 = KC.load([p453])
    return r452, r453


def select(pas, rows, r452, r453, prior=(), only=None, alane=None):
    """the rows a pass runs on: open rows of its class; B52 only on rows some B42 record ran on (sparse / medium)"""
    ays = lane_a_ys(r452)
    cur = merged(list(prior))[0] if prior else []
    rs = open_keys(rows, sep452(r452), sep453(r453), sep454(cur))
    yof = {(x[0], x[1]): KC.parse_label(x[4])[0] for x in rs}
    if pas == 'A':
        rs = [x for x in rs if yof[(x[0], x[1])] in ays]
    elif pas in ('B42', 'B52'):
        rs = [x for x in rs if not heavy(yof[(x[0], x[1])])]
    elif pas in M3:                             # sparse / medium rows whose states are residue-EQUAL mod 2
        rs = [x for x in rs if not heavy(yof[(x[0], x[1])]) and res2eq(x[4])]
    else:
        rs = [x for x in rs if heavy(yof[(x[0], x[1])])]
    if only:
        rs = [x for x in rs if yof[(x[0], x[1])] in only]
    if alane is not None:
        rs = [x for x in rs if (yof[(x[0], x[1])] in ays) == alane]
    return rs


# --- the worker -------------------------------------------------------------------------------------------------------
class Guard(Exception):
    pass


def _alarm(signum, frame):
    raise Guard()


def task(job):
    s, i, a, b, lab, pas, guard, deadline = job
    lane, rungs = PASSES[pas]
    t, u = P.parse(a), P.parse(b)
    rec = KC._base(s, i, lab, t, u)
    rec.update(**{'pass': pas, 'lane': lane, 'cls': ycls(rec['y']), 'K': None, 'm': None, 'states': None,
                  'rung': None, 'tries': [], 'rounds': [], 'fast_round': None, 'checked': None})
    if deadline is not None:
        left = int(deadline - time.time())
        if left < 30:
            rec.update(verdict='not-run', guard=guard, sec=0.0)
            return rec
        guard = min(guard, left)
    rec['guard'] = guard
    cur = [None]
    t0 = time.time()
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(guard)
    try:
        if lane == 'A':
            cur[0] = 'fast'
            B, g = KC.fast_rounds(t, u, R_A, rec['rounds'])      # fast_pass raises unless check accepted
            signal.alarm(0)
            cur[0] = None
            if g.verdict == 'separated':
                rec.update(verdict='separated', fast_round=B, K=g.stats['K'], states=g.stats['states'],
                           min_open=KC.min_open(rec['rounds'], g.stats['K']))
                cert = g.cert
            else:
                rec.update(verdict='undecided(%s)' % ','.join(g.bounds_hit), fast_round=B)
        else:
            v, K, m, st, cert = 'merged', None, None, None, None
            for K_, m_ in rungs:
                cur[0] = [K_, m_]
                v, info = PR.period_separate(t, u, K_, m_)
                rec['tries'].append([K_, m_, v, info.get('states', info.get('reason'))])
                if v == 'separated':
                    K, m, st, cert = K_, m_, info['states'], info['cert']
                    break
            signal.alarm(0)
            cur[0] = None
            rec.update(verdict=v if v == 'separated' else C3.combine(rec['tries']), K=K, m=m, states=st)
        if rec['verdict'] == 'separated':                       # the driver's own check, on the exact pair
            rec['checked'] = P.check(cert, t, u) is True
            rec['ntrans'] = len(cert.trans)
    except Guard:
        rec.update(verdict='timeout', rung=cur[0] if lane == 'B' else len(rec['rounds']) + 1)
    except MemoryError as e:                                   # poolguard.MemoryCapExceeded
        rec.update(verdict='memory', rung=cur[0] if lane == 'B' else len(rec['rounds']) + 1, err=str(e)[:200])
    finally:
        signal.alarm(0)
    rec['sec'] = round(time.time() - t0, 2)
    return rec


def run(outp, pas, guard, W, memcap=4.0, deadline=None, prior=None, only=None, alane=None):
    r452, r453 = load_prior()
    rs = select(pas, KC.rows(), r452, r453, KC.load(prior) if prior else (), only, alane)
    dl = None if deadline is None else time.time() + deadline
    jobs = sorted([(s, i, a, b, lab, pas, guard, dl) for s, i, a, b, lab in rs],
                  key=lambda j: (len(j[2]) + len(j[3]), j[0], j[1]))
    pending = {(j[0], j[1]): j for j in jobs}
    print('pass %s: %d jobs, guard %d s, %d workers, memcap %.1f GB, deadline %s' % (
        pas, len(jobs), guard, W, memcap, deadline), flush=True)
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
                except Exception as e:
                    print('backstop / error: %r; terminating the pool, %d rows lost' % (e, len(pending)), flush=True)
                    pool.terminate()
                    pool = None
                    for s, i, a, b, lab, _, _, _ in pending.values():
                        rec = KC._base(s, i, lab, P.parse(a), P.parse(b))
                        rec.update(**{'pass': pas, 'lane': PASSES[pas][0], 'cls': ycls(rec['y']), 'verdict': 'lost',
                                      'K': None, 'm': None, 'states': None, 'rung': None, 'tries': [], 'rounds': [],
                                      'fast_round': None, 'checked': None, 'guard': guard, 'err': repr(e)[:200],
                                      'sec': 0.0})
                        emit(rec)
                    pending = {}
                    break
                pending.pop(key(rec), None)
                emit(rec)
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
SOURCES = ('452', '453', '454A', '454B')


def union(rows, r452, r453, r454):
    """per row key: the set of sources that separated it (452 lane records, 453 period records, 454 lane A, 454 lane
    B); a row counts once however many sources separated it"""
    cur = merged(list(r454))[0]
    by = {(x[0], x[1]): set() for x in rows}
    for k in sep452(r452):
        by[k].add('452')
    for k in sep453(r453):
        by[k].add('453')
    for r in cur:
        if r['verdict'] == 'separated' and r.get('checked') is True:     # only a re-checked certificate counts
            by[key(r)].add('454' + r['lane'])
    return by


def lanes_of(srcs):
    """the lanes behind a set of sources: fast (452 lane: 452, 454A), period (453, 454B)"""
    return {'fast' if s in ('452', '454A') else 'period' for s in srcs}


def per_y(rows, by):
    """per y: (rows, separated rows, status 'full' / 'partial' / 'none', lanes that separated some row)"""
    out = {}
    g = defaultdict(list)
    for x in rows:
        g[KC.parse_label(x[4])[0]].append((x[0], x[1]))
    for y, ks in g.items():
        sep = [k for k in ks if by[k]]
        st = 'full' if len(sep) == len(ks) else 'partial' if sep else 'none'
        out[y] = dict(rows=len(ks), sep=len(sep), status=st,
                      lanes=set().union(*(lanes_of(by[k]) for k in sep)) if sep else set())
    return out


def twins(cur, dup):
    """(pass, rep, n, p) -> (verdict of rep's row, verdict of the duplicate label's row), for rows run under both
    labels of a duplicate pair (identical terms: a budget stop may differ, a finished verdict should not)"""
    by = {(r['pass'], r['y'], r['n'], r['p']): r['verdict'] for r in cur}
    out = {}
    for (pas, y, n, p), v in by.items():
        rep = dup.get(y, y)
        if rep != y and (pas, rep, n, p) in by:
            out[(pas, rep, n, p)] = (by[(pas, rep, n, p)], v)
    return out


RUNS = {  # the lefford runs (~/ccp/s454, 2026-12-06/07); run tag -> parameters
    'a': 'A, R = 4, guard 300 s, 14 workers, memcap 3 GB, deadline 3,000 s (reached: 267 rows not-run), wall 3,000 s; '
         'concurrent with b42s06 + bd1',
    'b42s06': 'B42 on yS06 (the sparse y outside lane A), guard 900 s, 6 workers, memcap 4 GB, deadline 3,600 s, '
              'wall 2,117 s',
    'bd1': 'B52d on the dense / explosion y outside lane A, guard 120 s (cut from 600 s), 12 workers, memcap 4 GB, '
           'deadline 4,200 s, wall 2,262 s',
    'b42': 'B42 on the sparse / medium rows of lane-A y open after run a, guard 900 s, 32 workers, memcap 4 GB, '
           'deadline 2,700 s (16 guards cut), wall 2,700 s',
    'b52': 'B52 on the sparse / medium rows open after a, b42s06, b42, guard 600 s (cut from 900 s), 24 workers, '
           'memcap 4 GB, deadline 3,300 s, wall 768 s; concurrent with bd2',
    'bd2': 'B52d on the dense / explosion rows of lane-A y open after run a, guard 120 s (cut from 600 s), 8 workers, '
           'memcap 4 GB, deadline 3,300 s, wall 1,343 s',
    'b43': 'fix round 1 (controller ruling): B43 = (4,3) on the 54 residue-equal-mod-2 open sparse / medium rows, guard '
           '600 s, 27 workers, memcap 4 GB, no deadline, wall 709 s',
    'b53': 'fix round 1: B53 = (5,3) on the rows B43 left open, guard 600 s, 27 workers, memcap 4 GB, no deadline, '
           'wall 67 s',
}


def cap_kind(reason, caps=PR.Caps()):
    """which cap a 'states S trans T configs C' reason hit (the first one at or over its limit)"""
    try:
        _, st, _, tr, _, cf = reason.split()
        st, tr, cf = int(st), int(tr), int(cf)
    except (AttributeError, ValueError):
        return 'other'
    for name, v, lim in (('states', st, caps.maxst), ('trans', tr, caps.maxtr), ('configs', cf, caps.maxcf)):
        if v >= lim:
            return name
    return 'other'


def _rung(r):
    """where a non-separation stopped: lane B the (K, m) running (timeout / memory) or last tried (cap / merged); lane A
    the fast round ('B<n>'); '-' when the row never started"""
    x = r.get('rung')
    if x is None and r.get('tries'):
        x = r['tries'][-1][:2]
    if x is None and r.get('rounds'):
        x = len(r['rounds'])
    if x is None:
        return '-'
    return '(%d,%d)' % tuple(x) if isinstance(x, list) else 'B%d' % x


def _st(r):
    return '%d.%d~%d.%d' % (*r['a'], *r['b'])


MEMSUM = ('114 (phase 1: a 14 x 3 + b42s06 6 x 4 + bd1 12 x 4) / 128 (b42: 32 x 4); b52 + bd2 128; b43 / b53 108 '
          '(27 x 4)')


def res_eq_open(rows, r452, r453, cur):
    """the sparse / medium rows open after every pass except the m = 3 passes, whose states are residue-EQUAL mod 2
    (the B43 / B53 job set)"""
    base = [r for r in cur if r['pass'] not in M3]
    by = union(rows, r452, r453, base)
    return [x for x in rows if not by[(x[0], x[1])] and not heavy(KC.parse_label(x[4])[0]) and res2eq(x[4])]


def ending(vs):
    """how a residue-equal row ended at the m = 2 rungs, from its {pass: verdict}"""
    a, b = vs.get('B42', '-'), vs.get('B52', '-')
    if a == b == 'merged':
        return 'merged at both'
    if a == 'timeout':
        return 'B42 timeout, B52 %s' % b
    if a == 'cap' and b == 'cap':
        return 'cap at both'
    if 'cap' in (a, b):
        return 'cap at %s, %s at the other' % ('(4,2)' if a == 'cap' else '(5,2)', b if a == 'cap' else a)
    return 'B42 %s, B52 %s' % (a, b)


def e_section(rows, r452, r453, cur):
    """(E): the residue-equal-mod-2 open sparse / medium rows before the m = 3 passes, and what those passes did"""
    eq = res_eq_open(rows, r452, r453, cur)
    lab = {(x[0], x[1]): KC.parse_label(x[4]) for x in eq}
    vs = defaultdict(dict)
    for r in cur:
        vs[key(r)][r['pass']] = r['verdict']
    base = [r for r in cur if r['pass'] not in M3]
    by0 = union(rows, r452, r453, base)
    light = [x for x in rows if not by0[(x[0], x[1])] and not heavy(KC.parse_label(x[4])[0])]
    hard2 = ('yS02', 'yX00')
    L = []
    w = L.append
    w('(E) residue-EQUAL (mod 2) open sparse / medium rows before the m = 3 passes [measured; computed from the records]')
    w('-' * 118)
    ys = Counter(lab[k][0] for k in lab)
    w('  open sparse / medium rows before m = 3: %d; residue-equal mod 2: %d over %d y (%d in the %d y other than %s,'
      ' %d in %s)' % (len(light), len(eq), len(ys), sum(v for y, v in ys.items() if y not in hard2),
                      len([y for y in ys if y not in hard2]), '/'.join(hard2),
                      sum(v for y, v in ys.items() if y in hard2), '/'.join(hard2)))
    w('  open totals of %s (all rows, residue-equal or not): %s' % ('/'.join(hard2), ', '.join(
        '%s %d' % (y, sum(KC.parse_label(x[4])[0] == y for x in light)) for y in hard2)))
    w('  per pair: %s' % ', '.join('%s %d' % kv for kv in sorted(Counter(
        '%d.%d~%d.%d' % (*lab[k][3], *lab[k][4]) for k in lab).most_common(), key=lambda kv: -kv[1])))
    w('  per y: %s' % ', '.join('%s %d' % kv for kv in sorted(ys.items())))
    end = Counter(ending(vs[k]) for k in lab)
    w('  ending at the m = 2 rungs: %s' % '; '.join('%s %d' % kv for kv in sorted(end.items(), key=lambda kv: -kv[1])))
    w('    aggregates: merged at both %d; timeout at B42 %d; some cap (one rung or both) %d (overlap with the B42'
      ' timeouts %d)' % (end['merged at both'], sum(v for e, v in end.items() if e.startswith('B42 timeout')),
                         sum(v for e, v in end.items() if 'cap' in e),
                         sum(v for e, v in end.items() if e.startswith('B42 timeout') and 'cap' in e)))
    m3 = [r for r in cur if r['pass'] in M3]
    w('  m = 3 passes (B43 = (4,3), then B53 = (5,3) on the rows B43 left open; fix round 1, controller ruling):')
    if not m3:
        w('    not run')
        return L
    for pas in M3:
        rr = [r for r in m3 if r['pass'] == pas]
        w('    %s %d rows: %s' % (pas, len(rr), ', '.join('%s %d' % kv for kv in sorted(Counter(
            r['verdict'] for r in rr).items())) or '-'))
    sep = {key(r) for r in m3 if r['verdict'] == 'separated'}
    w('    separated by m = 3 [checked]: %d of %d; still open %d' % (len(sep & set(lab)), len(lab),
                                                                     len(set(lab) - sep)))
    w('    separated by pair: %s' % (', '.join('%s %d' % kv for kv in sorted(Counter(
        '%d.%d~%d.%d' % (*lab[k][3], *lab[k][4]) for k in lab if k in sep).items())) or '-'))
    w('    separated by y: %s' % (', '.join('%s %d' % kv for kv in sorted(Counter(
        lab[k][0] for k in lab if k in sep).items())) or '-'))
    w('    still open by y: %s' % (', '.join('%s %d' % kv for kv in sorted(Counter(
        lab[k][0] for k in lab if k not in sep).items())) or '-'))
    return L


def table(paths, p452=P452, p453=P453):
    r452, r453 = load_prior(p452, p453)
    raw = KC.load(paths)
    cur, old = merged(raw)
    rows = KC.rows()
    lab = {(x[0], x[1]): KC.parse_label(x[4]) for x in rows}
    s2, s3 = sep452(r452), sep453(r453)
    op = open_keys(rows, s2, s3)
    by = union(rows, r452, r453, cur)
    py = per_y(rows, by)
    dup = C3.dup_ys(rows)
    seprec = [r for r in cur if r['verdict'] == 'separated' and r.get('checked') is True]
    L = []
    w = L.append
    w('Stage 454, Task 2: the two-lane census of the open engine rows -- table of %s' % ', '.join(
        os.path.relpath(p, HERE) if not os.path.relpath(p, HERE).startswith('..') else os.path.basename(p)
        for p in paths))
    w('=' * 118)
    w('[checked] = a certificate accepted by stage447_sep.check on the exact pair (inside the lane AND again by this')
    w('driver); [measured] otherwise. A timeout / memory / not-run / lost record is a budget stop: UNDECIDED. A lane-A')
    w('"undecided(...)" or a lane-B "merged" / "cap" is a finished non-separation of that lane, not a verdict about the')
    w('pair (every row is [kernel] non-convertible by Theorem S\').')
    w('Duplicate y: %s (term-for-term identical rows): 84 y labels = %d distinct y; rows stay indexed by the 2,772'
      % (', '.join('%s = %s' % (y, r) for y, r in sorted(dup.items()) if y != r), C3.distinct(set(py), dup)))
    w('  Stage 452 rows (84 x 33); both labels of a duplicate pair were run.')
    w('')
    w('(O) open rows before Stage 454 [checked against the committed records]')
    w('-' * 118)
    w('  rows %d; separated by 452 %d, by 453 %d, by both %d, by either %d; OPEN %d (y %d)' % (
        len(rows), len(s2), len(s3), len(s2 & s3), len(s2 | s3), len(op),
        len({lab[(x[0], x[1])][0] for x in op})))
    w('')
    w('(R) runs (lefford, Python 3.11, poolguard.Pool, maxtasksperchild=1; per-row guard = signal.alarm in the worker;')
    w('    parent backstop guard + %d s; jobs cheapest first by term size)' % BACKSTOP)
    for tag in sorted({r.get('run') for r in raw}, key=str):
        rr = [r for r in raw if r.get('run') == tag]
        w('  run %-5s %4d records  passes %s  %s' % (tag, len(rr), ','.join(sorted({r['pass'] for r in rr})),
                                                      RUNS.get(tag, '-')))
    w('  memory: per-worker poolguard caps summed to %s GB, above the 80 GB lefford note; lefford had ~170 GB'
      % MEMSUM)
    w('    available and never fell below 118 GB free during the runs [measured]')
    w('  records %d; current (one per pass x row) %d; superseded budget stops %d' % (len(raw), len(cur), len(old)))
    w('  separated records %d, checked = True %d [checked], checked = False %d' % (
        len(seprec), sum(r.get('checked') is True for r in seprec), sum(r.get('checked') is False for r in seprec)))
    w('')
    w('(P) per pass [measured verdict counts; separated = checked]')
    w('-' * 118)
    for pas in PASSES:
        rr = [r for r in cur if r['pass'] == pas]
        if not rr:
            continue
        gs = [r.get('guard') for r in rr if r.get('guard') is not None]
        w('  %-4s %4d rows  guard %s s (%d jobs cut shorter by the pass deadline)  %s' % (
            pas, len(rr), max(gs), sum(g < max(gs) for g in gs),
                                          ', '.join('%s %d' % kv for kv in sorted(Counter(
                                              r['verdict'] for r in rr).items()))))
        st = [r for r in rr if r['verdict'] == 'separated']
        if st and PASSES[pas][0] == 'A':
            w('       separating (round, K): %s' % ', '.join('B%d/K%d %d' % (k[0], k[1], v) for k, v in sorted(
                Counter((r['fast_round'], r['K']) for r in st).items())))
        if st:
            w('       states at separation: min %d, max %d; sec: max %.0f' % (
                min(r['states'] for r in st), max(r['states'] for r in st), max(r['sec'] for r in st)))
        bs = [r for r in rr if r['verdict'] in BUDGET or r['verdict'].startswith(('cap', 'undecided'))]
        if bs:
            w('       budget stops / caps by rung: %s' % ', '.join('%s@%s %d' % (k[0], k[1], v) for k, v in sorted(
                Counter((r['verdict'], _rung(r)) for r in bs).items())))
        cp = [r for r in rr if r['verdict'] == 'cap']
        if cp:
            w('       caps by kind (stage453_period.Caps %s: states, transitions, configurations): %s' % (
                list(PR.Caps()), ', '.join('%s %d' % kv for kv in sorted(Counter(
                    cap_kind(r['tries'][-1][3]) for r in cp).items()))))
    w('')
    new = {k for k, s in by.items() if s & {'454A', '454B'}}
    nA = {k for k, s in by.items() if '454A' in s}
    nB = {k for k, s in by.items() if '454B' in s}
    tot = {k for k, s in by.items() if s}
    w('(U) UNION 452 u 453 u 454 [checked]')
    w('-' * 118)
    w('  newly separated by Stage 454: %d rows (lane A %d, lane B %d, both %d)' % (len(new), len(nA), len(nB),
                                                                                 len(nA & nB)))
    w('  union separated %d of %d rows; still open %d' % (len(tot), len(rows), len(rows) - len(tot)))
    w('  by lane over all stages: fast lane (452 u 454A) %d, period lane (453 u 454B) %d, both %d' % (
        sum('fast' in lanes_of(s) for s in by.values()), sum('period' in lanes_of(s) for s in by.values()),
        sum(lanes_of(s) == {'fast', 'period'} for s in by.values())))
    full = sorted(y for y, d in py.items() if d['status'] == 'full')
    part = sorted(y for y, d in py.items() if d['status'] == 'partial')
    none = sorted(y for y, d in py.items() if d['status'] == 'none')
    w('  y fully separated (all 33 rows) %d [distinct %d]; partial %d [distinct %d]; none %d [distinct %d]' % (
        len(full), C3.distinct(full, dup), len(part), C3.distinct(part, dup), len(none), C3.distinct(none, dup)))
    w('  y separated by NEITHER lane (no row, any stage) under these budgets / caps (budget stops, not verdicts): %s'
      % (' '.join(none) or '-'))
    w('  y separated by one lane only: fast only %s; period only %s' % (
        ' '.join(sorted(y for y, d in py.items() if d['lanes'] == {'fast'})) or '-',
        ' '.join(sorted(y for y, d in py.items() if d['lanes'] == {'period'})) or '-'))
    w('')
    tw = twins(cur, dup)
    w('  duplicate-label consistency [measured]: %d (pass, n, p) run on both labels of a pair, same verdict %d%s' % (
        len(tw), sum(a == b for a, b in tw.values()), ''.join(
            '; DIFFER %s %s' % (k, v) for k, v in sorted(tw.items()) if v[0] != v[1])))
    w('')
    for x in e_section(rows, r452, r453, cur):
        w(x)
    w('')
    w('(Y) per y: class (R21; unclassified = sparse(default)), rows separated (union) / 33, status, lanes; Stage 454 rows: A / B separated; open rows')
    w('-' * 118)
    curk = defaultdict(list)
    for r in cur:
        curk[key(r)].append(r)
    for y in sorted(py):
        d = py[y]
        ks = [k for k in by if lab[k][0] == y]
        w('  %-6s %-15s %2d/%d %-7s %-12s A+%-2d B+%-2d open %2d%s' % (
            y, ycls(y), d['sep'], d['rows'], d['status'], ','.join(sorted(d['lanes'])) or '-',
            sum('454A' in by[k] for k in ks), sum('454B' in by[k] for k in ks), d['rows'] - d['sep'],
            '  (= %s)' % dup[y] if dup.get(y, y) != y else ''))
    w('')
    w('(N) newly separated rows by Stage 454 [checked]: y n p pair lane pass K/m (A: round) states')
    w('-' * 118)
    for r in sorted(seprec, key=lambda r: (r['y'], r['n'], r['p'], r['pass'])):
        w('  %-6s %2d %d %s %s %-4s K%d/%s states %d' % (r['y'], r['n'], r['p'], _st(r), r['lane'], r['pass'], r['K'],
                                                         'm%d' % r['m'] if r['m'] else 'B%d' % r['fast_round'],
                                                         r['states']))
    w('')
    still = sorted((k for k, s in by.items() if not s), key=lambda k: (lab[k][0], lab[k][1], lab[k][2]))
    w('(S) still-open rows (%d): y n p pair | Stage 454 records (pass:verdict@rung)' % len(still))
    w('-' * 118)
    for k in still:
        y, n, p, a, b = lab[k]
        w('  %-6s %2d %d %d.%d~%d.%d | %s' % (y, n, p, *a, *b, ' '.join(
            '%s:%s@%s' % (r['pass'], r['verdict'], _rung(r)) for r in curk.get(k, ())) or 'not run in 454'))
    return '\n'.join(L) + '\n'


def plan(prior):
    r452, r453 = load_prior()
    rows = KC.rows()
    pr = KC.load(prior) if prior else ()
    for pas in PASSES:
        for al in (None, True, False):
            rs = select(pas, rows, r452, r453, pr, alane=al)
            print(pas, 'alane', al, len(rs), 'y', ' '.join('%s:%d' % kv for kv in sorted(Counter(
                KC.parse_label(x[4])[0] for x in rs).items())))


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 5 and argv[2] in PASSES:
        kw, rest, i = {}, argv[5:], 0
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
            elif o == '--alane':
                kw['alane'] = {'yes': True, 'no': False}[v]
            else:
                raise SystemExit('unknown option %r' % o)
            i += 2
        run(argv[1], argv[2], int(argv[3]), int(argv[4]), **kw)
    elif argv and argv[0] == 'plan':
        plan(argv[1:])
    elif argv and argv[0] == 'collect' and len(argv) >= 3:
        collect(argv[1], argv[2:])
    elif argv and argv[0] == 'table' and len(argv) >= 2:
        sys.stdout.write(table(argv[1:]))
    else:
        raise SystemExit('usage: run OUT A|B42|B52|B52d|B43|B53 GUARD W [options] | plan [REC..] | collect OUT RUN=FILE... | '
                         'table REC...')


if __name__ == '__main__':
    main(sys.argv[1:])
