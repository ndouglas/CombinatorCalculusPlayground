# Stage 450: the DESC-GF census driver (lefford; poolguard.Pool). See probes/stage450_gf.py for the procedure.
#
# Reuses Stage 449's driver (probes/stage449_census.py: generators gen-fkb / gen-ctx / gen-refuted12, `undec`, the
# pool pattern: poolguard.Pool with min(W, 32) workers, apply_async per row, a row lost to a tripped memory cap retried
# once, then recorded as undecided(memory)).
# NOTE: undecided(memory) depends on the worker's memory, so it lies outside the deterministic-bounds rule; no row
# in this census tripped it.
#
# Runs:
#   run SET OUT W --dovetail R [--start N --count N]
#       the dovetailed DESC-GF: desc_gf(t, u, bounds_for(B)) for B = 1..R, stopping at the first separated /
#       convertible round (= stage450_gf.desc_gf_dovetail(t, u, R), unrolled here so that every round's label, deciding
#       phase and seconds are kept in 'history'). JSONL, one record per row, in row order; 'round' = the deciding (or
#       last) round, 'stats.phase' = GF-root / G0 / GF, 'stats.leaf_kind' = GF-root / L1 / L2 / L3-hnf / L3-div.
#       Every certificate is re-checked in the worker (stage450_gf.recheck, bound to the row: 'checked').
#       An undecided row also gets 'anatomy' (below). Run from probes/ so that recheck_file binds set rows.
#   summ OUT...                per-file tallies (verdicts, phases, leaf kinds, rounds, anatomy kinds)
#   compare OUT... -- BASE449... [--bdir DIR]  containment vs Stage 449 records (matched by (t, u) strings): every Stage 449
#                              separation must be separated here, at the same or an earlier round (a Stage 449
#                              fixed-bounds record counts as round 'fixed' <= bounds_for(3) componentwise); new
#                              separations counted
#   lagging OUT... -- BASE449... NEWSET [--bdir DIR]  the rows Stage 449 separated that OUT does not, as a set
#                              file (for a dovetailed second pass)
#   o17 OUT... --gg GG_ALL     rows O17's generic GF (gg_all.jsonl) separated that DESC-GF's round 1 does not
#   residue OUT... NEWSET      the still-undecided rows not known convertible, as a set file (Stage 449 format) with
#                              the anatomy kind appended to the label
#
# Anatomy of an undecided row (classification only; no verdict depends on it): one instrumented run of phase G0's
# search (= DESC-G0's search, stage449_desc._Search, which phase G0 of desc_gf runs unchanged) at the LAST round's
# bounds, recording every node where the leaf separator was tried and the node then failed (returned no decision):
#   'explode-vs-hnf'      one side has an hnf, the other's head normalisation hit max_term       (H1)
#   'hnf-vs-steps'        one side has an hnf, the other hit head_steps (no blow-up)
#   'explode-vs-explode'  both sides hit max_term                                                 (H2)
#   'explode-vs-steps', 'steps-vs-steps'  (as named; the two statuses sorted alphabetically)
# kind(row) = H1 if any failing node is explode-vs-hnf, else H2 if any is explode-vs-explode, else other
# (other = no such node: depth / node / split / lift / head_steps-only failures).
import json
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(200000)

import stage447_sep as P          # noqa: E402
import stage449_desc as D         # noqa: E402
import stage450_gf as G           # noqa: E402
from stage449_census import load, _med, MAX_WORKERS   # noqa: E402

MEM_CAP = int(3.5 * 2 ** 30)


# --- anatomy ----------------------------------------------------------------------------------------------------------
class _AnatSearch(D._Search):
    """DESC-G0's search, recording the failing leaf nodes (L2 / both head-divergent) by head-normalisation status"""

    def __init__(self, bounds):
        super().__init__(bounds)
        self.fails = Counter()

    def go(self, a, b, depth):
        r = super().go(a, b, depth)
        if r is None and a != b:
            ha, _, wa = self.hnf_memo.get(a, (0, 0, 'unvisited'))
            hb, _, wb = self.hnf_memo.get(b, (0, 0, 'unvisited'))
            if 'unvisited' in (wa, wb) or (ha is not None and hb is not None):
                return r                            # max_nodes before visiting, or an hnf-hnf node
            st = sorted('hnf' if w is None else {'max_term': 'explode', 'head_steps': 'steps'}[w] for w in (wa, wb))
            self.fails['%s-vs-%s' % tuple(st)] += 1
        return r


def anatomy(t, u, bounds):
    S = _AnatSearch(bounds)
    for n in range(1, bounds.max_depth + 1):
        if S.run_pass(t, u, n) is not None:
            break
        if not S.depth_limited and 'max_nodes' not in S.hit:
            break
    f = S.fails
    kind = 'H1' if f['explode-vs-hnf'] else 'H2' if f['explode-vs-explode'] else 'other'
    return {'kind': kind, 'nodes': dict(sorted(f.items()))}


# --- runs -------------------------------------------------------------------------------------------------------------
def _task(args):
    """one row: the record (deterministic apart from 'sec' / history seconds)"""
    from poolguard import MemoryCapExceeded
    setname, i, a, b, lab, R = args
    t, u = P.parse(a), P.parse(b)
    rec = {'set': setname, 'i': i, 'label': lab, 'max_round': R}
    t0 = time.time()
    try:
        hist = []
        for B in range(1, R + 1):
            t1 = time.time()
            r = G.desc_gf(t, u, G.bounds_for(B))
            hist.append([B, r.label(), r.stats.get('phase'), round(time.time() - t1, 2)])
            print('# row %d round %d: %s %s %.1fs' % (i, B, r.label(), r.stats.get('phase'), hist[-1][3]),
                  file=sys.stderr, flush=True)       # progress only
            if r.verdict in ('separated', 'convertible'):
                break
        rec['history'] = hist
        rec['round'] = B
        if r.verdict not in ('separated', 'convertible'):
            hit = set(r.bounds_hit) | {'max_round'}
            r = D.Result('undecided', tuple(x for x in G.BOUND_NAMES if x in hit), None, r.stats)
            rec['anatomy'] = anatomy(t, u, G.bounds_for(R))
    except MemoryCapExceeded:
        rec.update(verdict='undecided(memory)', stats={}, sec=round(time.time() - t0, 2))
        return rec
    rec['verdict'] = r.label()
    rec['stats'] = r.stats
    if r.cert is not None:
        js = r.cert.to_json()
        rec['checked'] = G.recheck(js, t, u)
        rec['cert'] = json.loads(js)
    rec['sec'] = round(time.time() - t0, 2)
    return rec


def run(setname, outp, W, R, start=0, count=None):
    from poolguard import Pool
    W = min(int(W), MAX_WORKERS)
    rows = P.read_set(setname)
    idx = range(start, len(rows) if count is None else min(len(rows), start + count))
    jobs = [(setname, i, rows[i][0], rows[i][1], rows[i][2], R) for i in idx]
    t0 = time.time()
    recs = {}
    for attempt in (1, 2):                     # a row lost to a worker's tripped memory cap is retried once
        failed = []
        with Pool(W, mem_cap=MEM_CAP) as p:
            pending = [(j, p.apply_async(_task, (j,))) for j in jobs]
            for j, ar in pending:
                try:
                    rec = ar.get()
                except MemoryError:            # poolguard.MemoryCapExceeded: a tripped worker refused the row
                    failed.append(j[1])
                    continue
                recs[rec['i']] = rec
                print(rec['i'], rec['label'], rec['verdict'], rec['stats'].get('phase'),
                      rec['stats'].get('leaf_kind'), rec.get('round'), rec.get('anatomy', {}).get('kind'),
                      rec['sec'], flush=True)
        jobs = [j for j in jobs if j[1] in set(failed)]
        if not jobs:
            break
    for j in jobs:                             # failed twice: the resource bound 'memory'
        recs[j[1]] = {'set': j[0], 'i': j[1], 'label': j[4], 'verdict': 'undecided(memory)', 'stats': {}, 'sec': 0,
                      'max_round': R}
    with open(outp, 'w') as f:                 # row order, independent of scheduling
        for i in sorted(recs):
            f.write(json.dumps(recs[i], sort_keys=True) + '\n')
    print('# done %d rows in %.0fs' % (len(recs), time.time() - t0), flush=True)


# --- summaries --------------------------------------------------------------------------------------------------------
def summ(path):
    recs = load(path)
    v = Counter(r['verdict'].split('(')[0] for r in recs)
    sep = [r for r in recs if r['verdict'] == 'separated']
    phase = Counter(r['stats'].get('phase') for r in sep)
    kinds = Counter(r['stats'].get('leaf_kind') for r in sep)
    lev = Counter(r['stats'].get('leaf_level', '').split('.')[0][:3] for r in sep if r['stats'].get('leaf_level'))
    st = [r['stats']['states'] for r in sep]
    rounds = Counter(r.get('round') for r in sep)
    und = Counter(r['verdict'] for r in recs if r['verdict'].startswith('undecided'))
    anat = Counter(r.get('anatomy', {}).get('kind') for r in recs if r['verdict'].startswith('undecided'))
    unchecked = sum(1 for r in recs if 'cert' in r and not r.get('checked'))
    print('==', path, len(recs), 'rows; %.0f s summed' % sum(r['sec'] for r in recs))
    print('  verdicts:', dict(sorted(v.items())))
    print('  phase:', dict(sorted(phase.items())), ' leaf kinds:', dict(sorted(kinds.items())),
          ' leaf level:', dict(sorted(lev.items())))
    print('  states median/max:', _med(st), '/', max(st) if st else '-', ' separating round:',
          dict(sorted(rounds.items())))
    print('  undecided:', dict(sorted(und.items())), ' anatomy:', dict(sorted((str(k), x) for k, x in anat.items())))
    print('  certificates not checked in-worker:', unchecked)


def _norm(x):
    return P.show(P.parse(x))


def _key(rows, r):
    """the row's pair, normalised by show(parse(.)) so that set files from other generators match"""
    a, b, _ = rows[r['set']][r['i']]
    return _norm(a), _norm(b)


def _rows_of(recs, root=None):
    """the input rows of every set named in recs (paths resolved against root, e.g. Stage 449's probes/)"""
    def path(s):
        return s if root is None or s in P.SETS or os.path.isabs(s) else os.path.join(root, s)
    return {s: P.read_set(path(s)) for s in {r['set'] for r in recs}}


def compare(outs, bases, bdir=None):
    """containment: every Stage 449 separation separated here at the same or an earlier round (bdir: the directory
    Stage 449's set paths are relative to)"""
    new = {}
    recs = [r for p in outs for r in load(p)]
    rows = _rows_of(recs)
    for r in recs:
        new[_key(rows, r)] = r
    base = [r for p in bases for r in load(p)]
    brows = _rows_of(base, bdir)
    n = lost = later = matched = 0
    lost_l, later_l = [], []
    for r in base:
        k = _key(brows, r)
        if k not in new or r['verdict'] != 'separated':
            continue
        n += 1
        x = new[k]
        if x['verdict'] != 'separated':
            lost += 1
            lost_l.append((r['set'], r['i'], x['set'], x['i'], x['verdict']))
            continue
        br = r.get('round', 'fixed')
        if br != 'fixed' and x['round'] > br:
            later += 1
            later_l.append((r['set'], r['i'], br, x['round']))
        matched += 1
    bsep = {_key(brows, r) for r in base if r['verdict'] == 'separated'}
    bseen = {_key(brows, r) for r in base}
    gained = [x for k, x in new.items() if x['verdict'] == 'separated' and k in bseen and k not in bsep]
    print('Stage 449 separations present here: %d; still separated: %d; LOST: %d; later round: %d'
          % (n, matched, lost, later))
    for x in lost_l[:20] + later_l[:20]:
        print('   ', x)
    print('new separations (Stage 449 not separated):', len(gained), dict(Counter(
        (x['stats'].get('phase'), x['round']) for x in gained)))


def lagging(outs, bases, newset, bdir=None):
    """the rows of OUT separated by Stage 449 (BASE) but not separated here, as a set file (label suffixed with
    'src=SET#i') for a dovetailed second pass (containment)"""
    recs = [r for p in outs for r in load(p)]
    rows = _rows_of(recs)
    base = [r for p in bases for r in load(p)]
    brows = _rows_of(base, bdir)
    bsep = {_key(brows, r): r.get('round', 'fixed') for r in base if r['verdict'] == 'separated'}
    n = 0
    with open(newset, 'w') as f:
        f.write('# rows of %s separated by Stage 449 (%s) but not by this run; generated by '
                'probes/stage450_census.py lagging\n' % (' '.join(outs), ' '.join(bases)))
        for r in recs:
            k = _key(rows, r)
            if r['verdict'] != 'separated' and k in bsep:
                f.write('%s | %s | %s r449=%s src=%s#%d\n' % (k[0], k[1], r['label'], bsep[k], r['set'], r['i']))
                n += 1
    print(n, 'rows')


def o17(outs, gg):
    """rows O17's generic GF separated (r == 'SEP') that DESC-GF's round 1 does not"""
    recs = [r for p in outs for r in load(p)]
    rows = _rows_of(recs)
    new = {_key(rows, r): r for r in recs}
    n = 0
    miss = []
    orows = {}
    for line in open(gg):
        o = json.loads(line)
        if o.get('r') != 'SEP':
            continue
        if o['set'] not in orows:                  # O17's set files, relative to gg_all.jsonl's directory
            orows[o['set']] = P.read_set(os.path.join(os.path.dirname(os.path.abspath(gg)), o['set']))
        a, b, _ = orows[o['set']][o['i']]
        x = new.get((_norm(a), _norm(b)))
        if x is None:
            continue
        n += 1
        if not (x['verdict'] == 'separated' and x['round'] == 1):
            miss.append((o['set'], o['i'], x['set'], x['i'], x['verdict'], x.get('round'), o.get('st'),
                         [h[:3] for h in x.get('history', [])]))
    print('O17 separations matched:', n, '; not separated at round 1:', len(miss))
    for m in miss:
        print('   ', json.dumps(m))


def residue(outs, newset, exclude=()):
    n = 0
    with open(newset, 'w') as f:
        f.write('# Stage 450 census: every pair left undecided by desc_gf_dovetail that is NOT known convertible '
                '(the Stage 449 residue re-run); label = source label, verdict after the dovetail (max_round in the '
                'verdict), anatomy kind (H1 hnf-vs-explode / H2 explode-vs-explode / other) and the failing node '
                'counts of the last round\'s phase-G0 search; generated by probes/stage450_census.py residue\n')
        for p in outs:
            rows = None
            for r in load(p):
                if not r['verdict'].startswith('undecided') or any(e in r['label'] for e in exclude):
                    continue
                rows = rows or P.read_set(r['set'])
                a, b, _ = rows[r['i']]
                an = r.get('anatomy', {})
                f.write('%s | %s | %s v450=%s r=%d kind=%s nodes=%s\n' % (
                    a, b, r['label'], r['verdict'], r.get('max_round', 0), an.get('kind'),
                    ','.join('%s:%d' % kv for kv in an.get('nodes', {}).items())))
                n += 1
    print(n, 'rows')


def _opts(args):
    kw, rest = {}, []
    i = 0
    while i < len(args):
        if args[i] in ('--start', '--count', '--dovetail'):
            kw[args[i][2:]] = int(args[i + 1])
            i += 2
        elif args[i] in ('--gg', '--bdir'):
            kw[args[i][2:]] = args[i + 1]
            i += 2
        else:
            rest.append(args[i])
            i += 1
    return kw, rest


def main(argv):
    kw, rest = _opts(argv[1:])
    if argv[:1] == ['run'] and len(rest) == 3 and 'dovetail' in kw:
        run(rest[0], rest[1], int(rest[2]), kw['dovetail'], kw.get('start', 0), kw.get('count'))
    elif argv[:1] == ['summ']:
        for p in rest:
            summ(p)
    elif argv[:1] == ['compare'] and '--' in rest:
        k = rest.index('--')
        compare(rest[:k], rest[k + 1:], kw.get('bdir'))
    elif argv[:1] == ['lagging'] and '--' in rest:
        k = rest.index('--')
        lagging(rest[:k], rest[k + 1:-1], rest[-1], kw.get('bdir'))
    elif argv[:1] == ['o17'] and 'gg' in kw:
        o17(rest, kw['gg'])
    elif argv[:1] == ['residue'] and len(rest) >= 2:
        residue(rest[:-1], rest[-1])
    else:
        raise SystemExit('usage: run SET OUT W --dovetail R [--start N --count N] | summ OUT... | '
                         'compare OUT... -- BASE449... [--bdir DIR] | lagging OUT... -- BASE449... NEWSET [--bdir DIR] | o17 OUT... --gg GG_ALL | residue OUT... NEWSET')


if __name__ == '__main__':
    main(sys.argv[1:])
