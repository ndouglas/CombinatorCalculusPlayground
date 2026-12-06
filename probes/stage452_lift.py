# Stage 452, Task 3: lift_arg with a GF function part -- sample, measurement driver and report
# (docs/superpowers/specs/2026-12-06-kfast-design.md, Goal 4; the lift itself is in stage452_fast.py).
#
# * `sample_rows()`: the default-path sample: E x vs E y with E in {candidate 1's engine C0(twin1), cSF 0 0, X 1 S}
#   (head-divergent) and x, y distinct F(j, b) = stage447_sep.fjb(j, b), j <= 2, 1 <= b <= 4; every sixth
#   head-argument combination, 33 rows (11 per head). On every row DESC-G0 (stage449_desc.desc_g0 at its default
#   Bounds) separates through an argument split, i.e. through the DEFAULT stage449_desc.lift_arg (asserted when the
#   reference is written).
# * `write_ref(out)`: the reference records for the sample, written by the code AS COMMITTED BEFORE Task 3
#   (stage449_desc / stage450_gf / stage452_fast at 2811dfe): per row the certificate JSON and verdict of
#   desc_g0(Bounds()), desc_gf(bounds_for(1)) and desc_gf_fast_dovetail(R = 1), stored gzipped
#   (prototypes/stage452/lift_ref.jsonl.gz, `gzip -9 -n`). The Task 3 tests compare today's default path against it
#   byte for byte.
# * `q19_rows()`: the 29 Q19 rows that DESC-GF (with the Stage 451 joiner) left undecided at round 1 and separated at
#   round 2 (prototypes/stage452/q19_r1.jsonl.gz, q19n_r1.jsonl.gz), as indices into the regression set.
# * `run_rows(SET, OUT, idx, B)`: stage452_fast.desc_gf_lift at stage450_gf.bounds_for(B), fn_K = fast_K(B), on the
#   given rows (NO fast pass: the point is the descent); JSONL records with the verdict, the phase that decided, the
#   root certificate's level string (e.g. 'shape^argGF0.3'), the path (with 'fn' rungs) and stage452_fast.recheck.
# * CLI (from probes/):
#     sample OUT_TXT OUT_REF            write the sample set file and its reference records
#     q19 OUT [--round B]               run_rows on the 29 Q19 rows of the regression set
#     rows SET OUT I... [--round B]     run_rows on rows I of SET
#     anatomy OUT [--round B]           the top split of the 28 census U rows (JSONL; `anatomy()`)
#     report OUT Q19.jsonl CENSUS.jsonl... [NOTES.notes]   the stage452_lift.out text
#     certs OUT.jsonl.gz                the 29 Q19 rows' LiftCert JSON, bound to their rows (`write_certs`; gzip, mtime 0)
#     recheck-certs IN.jsonl.gz         stage452_fast.recheck of every stored certificate on its row (`recheck_certs`)
#
# Memory: single process; run under memguard.sh 3000 timeout 900.
import gzip
import json
import os
import sys
import time

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G
import stage452_fast as F
import stage452_sets as T

HERE = os.path.dirname(os.path.abspath(__file__))
PROTO = os.path.join(HERE, 'prototypes', 'stage452')
REGRESS = os.path.join(PROTO, 'regress.txt')
SAMPLE = os.path.join(PROTO, 'lift_sample.txt')
REF = os.path.join(PROTO, 'lift_ref.jsonl.gz')


# --- the default-path sample ------------------------------------------------------------------------------------------
def sample_rows():
    heads = [('C0(tw1)', T.C0(T.TW1)), ('cSF00', T.cSF(0, 0)), ('X1(S)', T.X(1, S_))]
    fj = [(j, b) for j in range(3) for b in range(1, 5)]
    combos = [(hn, E, p, q) for hn, E in heads for i, p in enumerate(fj) for q in fj[i + 1:]]
    rows = []
    for hn, E, p, q in combos[::6]:
        rows.append((P.app(E, P.fjb(*p)), P.app(E, P.fjb(*q)),
                     'L-arg:%s;F%d%d~F%d%d' % (hn, p[0], p[1], q[0], q[1])))
    return rows


S_ = P.S


def uses_arg_lift(cert):
    return cert is not None and cert.verdict == 'separated' and any(
        e['op'] == 'app' and e['comp'] == 1 for e in cert.path)


def _rec(r):
    return {'verdict': r.label(), 'cert': r.cert.to_json() if r.cert is not None else None}


def write_ref(out_txt, out_ref):
    rows = sample_rows()
    with open(out_txt, 'w') as f:
        f.write('# Stage 452 Task 3 default-path sample (stage452_lift.sample_rows): E x vs E y, E head-divergent, '
                'x != y distinct F(j, b); DESC-G0 separates each through the default lift_arg\n')
        for t, u, lab in rows:
            f.write('%s | %s | %s\n' % (P.show(t), P.show(u), lab))
    with open(out_ref, 'w') as f:
        for i, (t, u, lab) in enumerate(rows):
            r0 = D.desc_g0(t, u, D.Bounds())
            if not uses_arg_lift(r0.cert):
                raise AssertionError('sample row %d does not separate through lift_arg' % i)
            rec = {'i': i, 'label': lab, 'desc_g0': _rec(r0), 'desc_gf': _rec(G.desc_gf(t, u, G.bounds_for(1))),
                   'fast': _rec(F.desc_gf_fast_dovetail(t, u, 1))}
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            print(i, lab, rec['desc_g0']['verdict'], rec['desc_gf']['verdict'], rec['fast']['verdict'], flush=True)


# --- the 29 Q19 round-2 rows ------------------------------------------------------------------------------------------
def _undecided_labels(path):
    out = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            r = json.loads(line)
            if not r['verdict'].startswith('separated'):
                out.append(r['label'])
    return out


def q19_rows():
    """indices into the regression set of the 29 rows Q19 found undecided at round 1"""
    labs = _undecided_labels(os.path.join(PROTO, 'q19_r1.jsonl.gz')) + \
        _undecided_labels(os.path.join(PROTO, 'q19n_r1.jsonl.gz'))
    rows = P.read_set(REGRESS)
    idx = []
    for lab in labs:
        hits = [i for i, (_, _, l2) in enumerate(rows) if l2.split(':')[:2] == lab.split(':')[:2]]
        if len(hits) != 1:
            raise AssertionError('Q19 label %r matches %d regression rows' % (lab, len(hits)))
        idx.append(hits[0])
    if len(idx) != 29:
        raise AssertionError('expected 29 Q19 round-2 rows, found %d' % len(idx))
    return idx


# --- measurement ------------------------------------------------------------------------------------------------------
def run_rows(setname, outp, idx, B=1):
    """desc_gf_lift(t, u, stage450_gf.bounds_for(B), fast_K(B)) on rows idx of SET (no fast pass: the point is the
    descent); one JSONL record per row, appended"""
    rows = P.read_set(setname)
    with open(outp, 'a') as f:
        for i in idx:
            a, b, lab = rows[i]
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = F.desc_gf_lift(t, u, G.bounds_for(B), F.fast_K(B))
            st = r.stats
            rec = {'set': os.path.relpath(setname, HERE), 'i': i, 'label': lab, 'round': B, 'verdict': r.label(),
                   'phase': st.get('phase'), 'root_level': st.get('root_level'), 'leaf_level': st.get('leaf_level'),
                   'leaf_kind': st.get('leaf_kind'), 'gf_lifts': st.get('gf_lifts'),
                   'lift_rejected': st.get('lift_rejected'), 'states': st.get('states'),
                   'size': [P.size(t), P.size(u)]}
            if r.cert is not None:
                js = r.cert.to_json()
                rec['format'] = json.loads(js)['format']
                rec['path'] = [[e['op'], e['comp']] + ([e['fn']] if 'fn' in e else []) for e in r.cert.path]
                rec['checked'] = F.recheck(js, t, u)
            rec['sec'] = round(time.time() - t0, 2)            # reported only; no verdict depends on it
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()
            print(i, lab, rec['verdict'], rec['phase'], rec['root_level'], rec['sec'], flush=True)


CENSUS_U = (('prototypes/stage452/engine.txt', (0, 30, 31, 32, 33, 34, 35, 37, 39, 60, 61, 62, 63, 64, 65, 67, 69,
                                                 90, 180, 750, 954)),
            ('prototypes/stage452/engine_ext.txt', (3, 237, 240, 543, 546, 1102, 1138)))


def anatomy(outp, B=1):
    """the top split of each census U row as DESC-GF's round-B search sees it (stage449_desc._Search.split /
    .hnf at stage450_gf.bounds_for(B)): head steps, whether the function parts / the arguments differ, and whether
    each of the four parts has an hnf within the caps; one JSONL record per row (an observation, not a proof of
    head-divergence)"""
    with open(outp, 'w') as f:
        for setname, idx in CENSUS_U:
            rows = P.read_set(os.path.join(HERE, setname))
            for i in idx:
                a, b, lab = rows[i]
                t, u = P.parse(a), P.parse(b)
                S = D._Search(G.bounds_for(B))
                (a2, s1), (b2, s2) = S.split(t), S.split(u)
                rec = {'set': setname, 'i': i, 'label': lab, 'round': B}
                if a2 is None or b2 is None:
                    rec['split'] = None
                else:
                    rec.update(split=[len(s1), len(s2)], fn_differ=a2[0] != b2[0], arg_differ=a2[1] != b2[1],
                               hnf=[S.hnf(x)[0] is not None for x in (a2[0], b2[0], a2[1], b2[1])],
                               sizes=[P.size(x) for x in (a2[0], b2[0], a2[1], b2[1])])
                f.write(json.dumps(rec, sort_keys=True) + '\n')
                print(setname, i, rec.get('split'), rec.get('fn_differ'), rec.get('arg_differ'), rec.get('hnf'),
                      flush=True)


def write_certs(outp, B=1):
    """the certificates themselves (the run_rows records keep only a `checked` flag): desc_gf_lift at
    stage450_gf.bounds_for(B), fn_K = fast_K(B), on the 29 Q19 rows; one JSONL record per row {set, i, label, t, u,
    verdict, cert} with the LiftCert JSON, re-checked by stage452_fast.recheck before it is written (raises
    otherwise); gzip with mtime 0, so the file is reproducible"""
    rows = P.read_set(REGRESS)
    recs = []
    for i in q19_rows():
        a, b, lab = rows[i]
        t, u = P.parse(a), P.parse(b)
        r = F.desc_gf_lift(t, u, G.bounds_for(B), F.fast_K(B))
        if r.label() != 'separated' or r.cert is None:
            raise AssertionError('Q19 row %d not separated by desc_gf_lift at round %d: %s' % (i, B, r.label()))
        js = r.cert.to_json()
        if not F.recheck(js, t, u):
            raise AssertionError('Q19 row %d: certificate rejected by stage452_fast.recheck' % i)
        recs.append(json.dumps({'set': os.path.relpath(REGRESS, HERE), 'i': i, 'label': lab, 't': a, 'u': b,
                                'round': B, 'verdict': 'separated', 'cert': json.loads(js)}, sort_keys=True))
        print(i, lab, 'cert ok', flush=True)
    with open(outp, 'wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', compresslevel=9, fileobj=raw, mtime=0) as f:
            f.write(('\n'.join(recs) + '\n').encode())


def recheck_certs(path):
    """stage452_fast.recheck of every stored certificate on its own row; returns (accepted, total); the row's
    terms must equal the set file's (so a certificate cannot be re-bound to another pair)"""
    with gzip.open(path, 'rt') as f:
        recs = [json.loads(x) for x in f if x.strip()]
    ok = 0
    for rec in recs:
        a, b, _ = P.read_set(os.path.join(HERE, rec['set']))[rec['i']]
        if (a, b) != (rec['t'], rec['u']):
            raise AssertionError('row %d: stored pair differs from %s' % (rec['i'], rec['set']))
        ok += F.recheck(json.dumps(rec['cert']), P.parse(a), P.parse(b)) is True
    return ok, len(recs)


def _load(path):
    return [json.loads(x) for x in open(path) if x.strip()]


def report(q19_path, census_paths, notes=()):
    """the stage452_lift.out text"""
    from collections import Counter
    L = ['Stage 452, Task 3: lift_arg with a GF function part -- stage452_fast.desc_gf_lift at round-1 bounds '
         '(stage450_gf.bounds_for(1), fn_K = fast_K(1) = 6), NO fast pass',
         '=' * 118]
    q = _load(q19_path)
    sep = [r for r in q if r['verdict'] == 'separated']
    desc = [r for r in sep if r['phase'] in ('G0L', 'GFL')]
    L.append('(Q) the 29 Q19 rows (regression set; undecided by DESC-GF + joiner at round 1, separated at round 2 by '
             'GF-root (0, 3))')
    L.append('  rows %d   separated %d   by the descent (phase G0L/GFL) %d   certificate rechecked %d' % (
        len(q), len(sep), len(desc), sum(r.get('checked') is True for r in sep)))
    L.append('  phase: %s' % ', '.join('%s %d' % kv for kv in sorted(Counter(r['phase'] for r in q).items())))
    L.append('  root level: %s' % ', '.join('%s %d' % kv for kv in sorted(
        Counter(r['root_level'] for r in sep).items())))
    L.append('  certificate format: %s' % ', '.join('%s %d' % kv for kv in sorted(
        Counter(r.get('format') for r in sep).items())))
    L.append('  sec: total %.1f, max %.1f (reported only)' % (sum(r['sec'] for r in q), max(r['sec'] for r in q)))
    L.append('  %-5s %-100s %-10s %-5s %s' % ('i', 'label', 'verdict', 'phase', 'root level / path'))
    for r in q:
        L.append('  %-5d %-100s %-10s %-5s %s %s' % (r['i'], r['label'][:100], r['verdict'][:10], r['phase'],
                                                     r['root_level'], r.get('path')))
    L.append('')
    L.append('(C) Task 2 census rows undecided by the fast lane (stage452_kcensus.out: undecided(fast_K,fast_caps) at '
             'R = 4), desc_gf_lift at round 1')
    c = [r for path in census_paths for r in _load(path)]
    L.append('  rows %d   verdicts: %s' % (len(c), ', '.join('%s %d' % kv for kv in sorted(
        Counter(r['verdict'] for r in c).items()))))
    L.append('  newly decided by the lift phases (G0L/GFL): %d   rows where a lift was attempted and rejected by '
             'the default (lift phases ran): %d' % (sum(r['phase'] in ('G0L', 'GFL') and r['verdict'] == 'separated'
                                                      for r in c), sum(bool(r.get('lift_rejected')) or
                                                                       r['phase'] in ('G0L', 'GFL') for r in c)))
    for r in c:
        L.append('  %-38s %-5d %-62s %-6s %-6s %s %s' % (r['set'], r['i'], r['label'][:62], r['phase'],
                                                         r.get('root_level'), r['verdict'], r['sec']))
    L += [''] + list(notes)
    return '\n'.join(L) + '\n'


def main(argv):
    B = 1
    if '--round' in argv:
        k = argv.index('--round')
        B = int(argv[k + 1])
        argv = argv[:k] + argv[k + 2:]
    if argv and argv[0] == 'sample' and len(argv) == 3:
        write_ref(argv[1], argv[2])
    elif argv and argv[0] == 'q19' and len(argv) == 2:
        run_rows(REGRESS, argv[1], q19_rows(), B)
    elif argv and argv[0] == 'rows' and len(argv) >= 4:
        run_rows(argv[1], argv[2], [int(x) for x in argv[3:]], B)
    elif argv and argv[0] == 'anatomy' and len(argv) == 2:
        anatomy(argv[1], B)
    elif argv and argv[0] == 'certs' and len(argv) == 2:
        write_certs(argv[1], B)
    elif argv and argv[0] == 'recheck-certs' and len(argv) == 2:
        ok, n = recheck_certs(argv[1])
        print('accepted %d / %d' % (ok, n))
        if ok != n:
            raise SystemExit(1)
    elif argv and argv[0] == 'report' and len(argv) >= 4:
        notes = open(argv[-1]).read().splitlines() if argv[-1].endswith('.notes') else ()
        paths = argv[3:-1] if notes else argv[3:]
        with open(argv[1], 'w') as f:
            f.write(report(argv[2], paths, notes))
    else:
        raise SystemExit('usage: sample OUT_TXT OUT_REF | q19 OUT | rows SET OUT I... [--round B] | '
                         'report OUT Q19 CENSUS... [NOTES.notes] | certs OUT | recheck-certs IN')


if __name__ == '__main__':
    main(sys.argv[1:])
