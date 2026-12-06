# Stage 451: audit of every claim that rests on a lazy "differs" verdict of stage413_lazy.lazy_compare or its port
# stage416_hc.lazy_compare.
#
# The flaw (P18, docs/rta97-p18-recon-2026-12-05.md (1c)): a no-hnf node gets the kind ('L', m), m = the number of
# permanent items found within a fixed head-step horizon, capped at 12; m is a timing artefact of the head run's phase,
# not an INF property, and both comparisons report 'differs' when only m differs. The corrected comparison
# (stage413_lazy.lazy_compare_shared; hc_compare(shared=True) below for hash-consed terms) compares no-hnf nodes on
# their COMMON item prefix only.
#
# Exactness of the screen: both comparisons run the same breadth-first queue, and they push the same children at
# every node where the kinds are equal. So the corrected comparison returns the SAME first difference (same node
# index) as the old one exactly when the old first difference is not an L-vs-L count mismatch; otherwise it goes on
# (and may differ later, or agree to the budget). A verdict that survives the screen is still the old heuristic
# (nf / hnf caps), not a certificate; certificates come from stage450_gf.desc_gf (checked) and replayed joins from
# stage451_join.join.
#
# Subcommands (single process unless W > 1; W > 1 uses poolguard.Pool):
#   buckets413 OUT.jsonl            the 14,043 Stage 413 refuted12 rows (prototypes/stage449/refuted12.txt): old and
#                                   corrected compare (stage413_lazy, budget 600) per row
#   cand416 N W OUT.jsonl           Stage 416's lazy-periodic check recomputed for every no-hnf term <= N leaves: the
#                                   first separating pair per coarse candidate (s, p), old vs corrected
#   screen FILE KIND N W OUT.jsonl  re-screen the separating pairs recorded in a committed output: KIND = deep
#                                   (stage422_deep SEPARATED lines, K = 400, budget 10,000), period1 (stage423_period1
#                                   REFUTED lines, K = 300, budget 500), budget (stage425_budget REFUTED lines, K = 300,
#                                   budget 2,000); N = terms enumerated per worker (1 suffices: terms are parsed)
#   cert IN.jsonl OUT.jsonl [R [MAXLEAVES [W]]]
#                                   every separating pair of a cand416 / screen JSONL: stage451_join.
#                                   desc_gf_join_dovetail(max_round R, default 1) -- the joiner, then DESC-GF; a
#                                   'separated' certificate is re-checked by stage449_desc.recheck
#   descent414 N W SHARED           stage414_descent (induction scheme 2) with lazy_compare (0) or the corrected one (1)
#   engine2                         the reading-sanity pairs of test_stage433_engine2, screened
#   compact IN.jsonl OUT.jsonl.gz   a run's JSONL without item strings, for prototypes/stage451/audit/
#   table                           print probes/stage451_audit.out from prototypes/stage451/audit/ and the committed
#                                   Stage 450 / 451 records
import gzip
import json
import os
import re
import sys
import time
from collections import Counter, deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(200000)


# --- the corrected comparison for hash-consed terms (port of stage413_lazy.lazy_compare_shared) ---------------------
def hc_compare(H, t, u, budget, shared):
    """stage416_hc.lazy_compare (shared=False) or the corrected comparison (shared=True); returns
    ('differs', node, kind_t, kind_u) or ('agree', nodes); kinds summarised ('N',) / ('H', k) / ('L', m)"""
    q = deque([(t, u)]); n = 0
    while q and n < budget:
        x, y = q.popleft(); n += 1
        if x == y: continue
        kx, cx = H.node(x); ky, cy = H.node(y)
        if shared:
            bad = kx[0] != ky[0] or (kx[0] != 'L' and kx != ky)
        else:
            bad = kx != ky
        if bad:
            return ('differs', n, _summ(kx), _summ(ky))
        q.extend(zip(cx, cy))
    return ('agree', n)


def _summ(k):
    return ['N'] if k[0] == 'N' else [k[0], k[1]]


def screen_pair(H, a, b, budget):
    """old vs corrected comparison on one pair: {'old': [..], 'new': [..], 'cls': unaffected | artefact-still-differs |
    artefact-agrees | old-agrees}. The corrected run is needed only when the old first difference is L vs L (see the
    header: otherwise the corrected comparison returns the same first difference)."""
    old = hc_compare(H, a, b, budget, False)
    if old[0] == 'agree':
        return {'old': list(old), 'new': None, 'cls': 'old-agrees'}
    if not (old[2][0] == 'L' and old[3][0] == 'L'):
        return {'old': list(old), 'new': list(old), 'cls': 'unaffected'}
    new = hc_compare(H, a, b, budget, True)
    cls = 'artefact-agrees' if new[0] == 'agree' else 'artefact-still-differs'
    return {'old': list(old), 'new': list(new), 'cls': cls}


SHOW_CAP = 5000   # store an item's string (for the certificate step) only up to this many leaves


def _item_rec(H, x):
    return {'leaves': H.leaves(x), 'show': H.show(x) if H.leaves(x) <= SHOW_CAP else None}


# --- Stage 416: the lazy-periodic check recomputed (stage416_verify.check_ + stage422_deep.exam) ---------------------
def coarse_periods(keys):
    """stage416_verify.coarse_periods, verbatim (that module parses argv at import)"""
    n = len(keys); out = []
    for p in range(1, n // 3 + 1):
        for s in range(0, n - 3 * p + 1):
            if all(keys[i] == keys[i + p] for i in range(s, n - p)):
                out.append((s, p)); break
    return out


def cand416_term(H, t, KS=300, BUD=1000, KD=400, BUDD=10000, PAIRS=8):
    """None for a term with an nf / hnf; else {'term', 'n', 'cands': [per (s, p) record]}. Per candidate: the first
    pair (i, i+p), i >= s, that stage416_verify's check (items at KS head steps, budget BUD) found different, screened;
    if the old verdict there was an artefact, the corrected comparison is run along i >= s until a pair differs.
    A candidate with no old difference at BUD (a lazy-periodic survivor) gets stage422_deep's exam (items at KD,
    pairs i in [s, s+PAIRS), budget BUDD), screened the same way."""
    H.reset()
    if H.nf(t) is not None or H.hnf(t) is not None:
        return None
    items = H.permanent_items(t, KS); n = len(items)
    keys = [H.INF(c, 3, 60) for c in items]
    out = []
    for s, p in coarse_periods(keys):
        rec = {'s': s, 'p': p, 'stage': 'verify'}
        for i in range(s, n - p):
            if items[i] == items[i + p]: continue
            r = screen_pair(H, items[i], items[i + p], BUD)
            if r['cls'] != 'old-agrees':
                rec.update(pair=[i, i + p], screen=r, a=_item_rec(H, items[i]), b=_item_rec(H, items[i + p]))
                break
        else:
            rec['stage'] = 'deep'
            dit = H.permanent_items(t, KD)
            for i in range(s, min(s + PAIRS, len(dit) - p)):
                r = screen_pair(H, dit[i], dit[i + p], BUDD)
                if r['cls'] != 'old-agrees':
                    rec.update(pair=[i, i + p], screen=r, a=_item_rec(H, dit[i]), b=_item_rec(H, dit[i + p]))
                    break
            else:
                rec['open'] = True
        if rec.get('screen', {}).get('cls') == 'artefact-agrees':
            src, bud = (items, BUD) if rec['stage'] == 'verify' else (H.permanent_items(t, KD), BUDD)
            for i in range(rec['pair'][0] + 1, len(src) - p):
                if src[i] == src[i + p]: continue
                r = hc_compare(H, src[i], src[i + p], bud, True)
                if r[0] == 'differs':
                    rec.update(new_pair=[i, i + p], new_screen=list(r), na=_item_rec(H, src[i]),
                               nb=_item_rec(H, src[i + p]))
                    break
        out.append(rec)
    return {'term': H.show(t), 'n': n, 'cands': out}


def _cand_init(N):
    import stage416_hc as H
    for k in range(1, N + 1):
        H.terms(k)
    H.freeze()
    _W['H'] = H


def _cand_one(t):
    H = _W['H']
    try:
        return cand416_term(H, t)
    except H.BudgetExceeded as e:
        return {'term': H.show(t), 'budget': str(e)}


def cmd_cand416(N, W, outp):
    """ids are passed to workers, as stage416_verify does: every process interns the same terms in the same order"""
    import stage416_hc as H
    allt = [t for k in range(1, N + 1) for t in H.terms(k)]
    t0 = time.time(); tally = Counter()
    if W > 1:
        from poolguard import Pool
        pool = Pool(W, initializer=_cand_init, initargs=(N,)); it = pool.imap(_cand_one, allt, chunksize=5)
    else:
        pool = None; _cand_init(N); it = map(_cand_one, allt)
    try:
        with open(outp, 'w') as f:
            for r in it:
                if r is None:
                    continue
                tally['no-hnf'] += 1
                if 'budget' in r:
                    tally['budget'] += 1
                elif r['cands']:
                    tally['flagged'] += 1
                    for c in r['cands']:
                        tally['cand ' + (c['screen']['cls'] if 'screen' in c else 'OPEN')] += 1
                else:
                    continue
                f.write(json.dumps(r, sort_keys=True) + '\n'); f.flush()
    finally:
        if pool is not None:
            pool.close(); pool.join()
    print(f"cand416 <= {N}: {dict(sorted(tally.items()))} ({time.time() - t0:.0f}s)", flush=True)


REFUTED12 = os.path.join(HERE, 'prototypes', 'stage449', 'refuted12.txt')


def parse412(s):
    """a term string as a stage412_conv_probe tuple term (S = 0)"""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def seq():
        t = None
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            tk = toks[pos[0]]; pos[0] += 1
            if tk == '(':
                x = seq(); pos[0] += 1
            else:
                x = 0
            t = x if t is None else (t, x)
        return t
    return seq()


def read_refuted12():
    rows = []
    for line in open(REFUTED12):
        if line.startswith('#') or not line.strip():
            continue
        a, b, lab = [x.strip() for x in line.split(' | ')]
        rows.append((a, b, lab))
    return rows


def screen413(t, u, budget=600):
    """stage413_lazy old vs corrected on a tuple pair, with the same exactness shortcut as screen_pair"""
    import stage413_lazy as L
    old = L.lazy_compare(t, u, budget)
    if old[0] == 'agree':
        return {'old': list(old), 'new': None, 'cls': 'old-agrees'}
    o = [old[0], old[1], list(old[2][:1]) if old[2][0] == 'N' else list(old[2]),
         list(old[3][:1]) if old[3][0] == 'N' else list(old[3])]
    if not (old[2][0] == 'L' and old[3][0] == 'L'):
        return {'old': o, 'new': o, 'cls': 'unaffected'}
    new = L.lazy_compare_shared(t, u, budget)
    n = list(new[:2]) if new[0] == 'agree' else [new[0], new[1], list(new[2][:1]), list(new[3][:1])]
    return {'old': o, 'new': n, 'cls': 'artefact-agrees' if new[0] == 'agree' else 'artefact-still-differs'}


def cmd_buckets413(outp):
    import stage413_inf as I
    t0 = time.time(); tally = Counter()
    with open(outp, 'w') as f:
        for i, (a, b, lab) in enumerate(read_refuted12()):
            r = screen413(parse412(a), parse412(b))
            I.reset()
            kind = lab.split('@')[0].split()[0]
            tally[(kind, r['cls'])] += 1
            f.write(json.dumps({'i': i, 'label': lab, **r}, sort_keys=True) + '\n')
    print(f"buckets413: {sorted(tally.items())} ({time.time() - t0:.0f}s)", flush=True)


# --- re-screen the separating pairs recorded in committed outputs (lefford: W workers, poolguard.Pool) ---------------
SCREEN_KINDS = {
    # kind: (line regex, K head steps for the items, budget)
    'deep': (re.compile(r"^SEPARATED (.+?) \(s=(\d+), p=(\d+), \d+ items\): \[(.*)\]$"), 400, 10000),
    'period1': (re.compile(r"^REFUTED (.+?): pair \((\d+), (\d+)\) (\d+)$"), 300, 500),
    'budget': (re.compile(r"^REFUTED (.+?): periods \[.*\] -> (\{.*\})$"), 300, 2000),
}


def screen_jobs(path, kind):
    rx = SCREEN_KINDS[kind][0]; jobs = []
    for line in open(path):
        m = rx.match(line.rstrip('\n'))
        if not m:
            continue
        if kind == 'deep':
            last = eval('[' + m.group(4) + ']')[-1]        # the separating pair: (i, -node)
            jobs.append((m.group(1), [(last[0], last[0] + int(m.group(3)), -last[1])]))
        elif kind == 'period1':
            jobs.append((m.group(1), [(int(m.group(2)), int(m.group(3)), int(m.group(4)))]))
        else:
            ref = eval(m.group(2))               # {p: (i, node)}
            jobs.append((m.group(1), [(i, i + p, node) for p, (i, node) in sorted(ref.items())]))
    return jobs


_W = {}


def _screen_init(N, kind):
    import stage416_hc as H
    for k in range(1, N + 1):
        H.terms(k)
    H.freeze()
    _W.update(H=H, kind=kind)


def _screen_one(job):
    H = _W['H']; kind = _W['kind']; K, bud = SCREEN_KINDS[kind][1:]
    from stage417_decreasing import parse
    s, pairs = job
    out = {'term': s, 'pairs': []}
    try:
        H.reset(); items = H.permanent_items(parse(s), K)
        for i, j, node in pairs:
            r = screen_pair(H, items[i], items[j], bud)
            r.update(pair=[i, j], node_recorded=node, a=_item_rec(H, items[i]), b=_item_rec(H, items[j]))
            out['pairs'].append(r)
    except H.BudgetExceeded as e:
        out['budget'] = str(e)
    return out


def cmd_screen(path, kind, N, W, outp):
    if kind in ('period1', 'budget'):
        os.environ.setdefault('HC_NODE_BUDGET', '100000000')   # as stage423_period1 / stage425_budget
    jobs = screen_jobs(path, kind)
    print(f"screen {kind}: {len(jobs)} terms from {path}", flush=True)
    t0 = time.time(); tally = Counter()
    if W > 1:
        from poolguard import Pool
        with Pool(W, initializer=_screen_init, initargs=(N, kind)) as pl, open(outp, 'w') as f:
            for r in pl.imap(_screen_one, jobs, chunksize=1):
                _screen_tally(r, tally); f.write(json.dumps(r, sort_keys=True) + '\n')
    else:
        _screen_init(N, kind)
        with open(outp, 'w') as f:
            for r in map(_screen_one, jobs):
                _screen_tally(r, tally); f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f"screen {kind}: {dict(sorted(tally.items()))} ({time.time() - t0:.0f}s)", flush=True)


def _screen_tally(r, tally):
    if 'budget' in r:
        tally['BUDGET'] += 1
    for x in r['pairs']:
        tally[x['cls']] += 1
        if x['cls'] != 'old-agrees' and x['old'][1] != x['node_recorded']:
            tally['node-mismatch'] += 1


# --- certificates / replayed joins on screened pairs ------------------------------------------------------------------
def cert_pair(a, b, R=1):
    """the joiner, then desc_gf_join_dovetail(max_round R), on one pair of term strings; verdicts are only checked
    certificates / replayed witnesses (stage450_gf, stage451_join)"""
    import stage447_sep as P
    import stage451_join as J
    t, u = P.parse(a), P.parse(b)
    t0 = time.time()
    r = J.desc_gf_join_dovetail(t, u, R)
    out = {'verdict': r.verdict, 'phase': r.stats.get('phase'), 'round': r.stats.get('round'),
           'bounds_hit': list(r.bounds_hit), 'sec': round(time.time() - t0, 1)}
    if r.verdict == 'separated':
        import stage449_desc as D
        out['rechecked'] = bool(D.recheck(r.cert.to_json(), t, u))
    return out


def _pairs_of(rec):
    """(tag, a_show, b_show) for every separating pair in a cand416 / screen record"""
    if 'cands' in rec:
        for c in rec['cands']:
            if 'screen' in c:
                yield ('cand s=%d p=%d %s' % (c['s'], c['p'], c['screen']['cls']), c['a']['show'], c['b']['show'])
            if 'new_pair' in c:
                yield ('cand-new s=%d p=%d' % (c['s'], c['p']), c['na']['show'], c['nb']['show'])
    for x in rec.get('pairs', ()):
        yield ('pair %s %s' % (x['pair'], x['cls']), x['a']['show'], x['b']['show'])


def _cert_one(job):
    term, tag, a, b, R, maxleaves = job
    if a is None or b is None or max(a.count('S'), b.count('S')) > maxleaves:
        res = {'verdict': 'skipped', 'why': 'item not stored or > %d leaves' % maxleaves}
    else:
        import signal
        sec = int(os.environ.get('AUDIT_CERT_SEC', '0'))   # a wall-clock guard: 'timeout' is reported, never a verdict

        def _alarm(signum, frame):
            raise TimeoutError()
        signal.signal(signal.SIGALRM, _alarm); signal.alarm(sec)
        try:
            res = cert_pair(a, b, R)
        except RecursionError:
            res = {'verdict': 'error', 'why': 'RecursionError'}
        except TimeoutError:
            res = {'verdict': 'timeout', 'why': 'AUDIT_CERT_SEC=%d' % sec}
        finally:
            signal.alarm(0)
    return {'term': term, 'tag': tag, 'la': a.count('S') if a else None, 'lb': b.count('S') if b else None, **res}


def cmd_cert(inp, outp, R=1, maxleaves=400, W=1):
    """every separating pair of a cand416 / screen JSONL: the joiner + DESC-GF (round <= R); a pair with an item over
    maxleaves leaves (or not stored) is reported 'skipped' (cost), never dropped"""
    jobs = [(rec['term'], tag, a, b, R, maxleaves) for rec in map(json.loads, open(inp)) for tag, a, b in _pairs_of(rec)]
    tally = Counter(); t0 = time.time()
    if W > 1:
        from poolguard import Pool
        pool = Pool(W); it = pool.imap(_cert_one, jobs, chunksize=1)
    else:
        pool = None; it = map(_cert_one, jobs)
    try:
        with open(outp, 'w') as f:
            for r in it:
                tally[r['verdict']] += 1
                f.write(json.dumps(r, sort_keys=True) + '\n'); f.flush()
    finally:
        if pool is not None:
            pool.close(); pool.join()
    print(f"cert {inp}: {len(jobs)} pairs {dict(sorted(tally.items()))} ({time.time() - t0:.0f}s)", flush=True)


# --- Stage 414 induction scheme 2 (stage414_descent) re-run with the corrected comparison ------------------------
def cmd_descent414(N, W, shared):
    """stage414_descent's main, with its class-membership test lazy_compare(x, m, 300) == 'agree' taken from
    stage413_lazy.lazy_compare (shared=0, the original) or lazy_compare_shared (shared=1); the old 'differs' can
    only hide members, so the original count of FAIL classes is an upper bound only if the comparison was sound"""
    import stage413_lazy as L
    import stage413_inf as I
    import stage414_descent as DS
    from stage412_conv_probe import terms, show
    from poolguard import Pool
    DS.lazy_compare = L.lazy_compare_shared if shared else L.lazy_compare
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    t0 = time.time()
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(DS.inf4, divs, chunksize=20):
            classes.setdefault(key, []).append(t)
    spine = [(k, v) for k, v in classes.items() if k[0] == 'L']
    with Pool(W, initializer=DS.init, initargs=(classes,)) as p:
        res = list(p.imap_unordered(DS.analyse, spine, chunksize=2))
    good = sum(1 for nu, n, best, t in res if best and best[0])
    print(f"descent414 <= {N} ({'lazy_compare_shared' if shared else 'lazy_compare'}): {len(classes)} classes, "
          f"{len(spine)} head-divergent; descent lands in smaller classes for {good} / {len(res)} "
          f"({time.time() - t0:.0f}s)", flush=True)


# --- Stage 433: the reading-sanity pairs of test_stage433_engine2.test_reading_sanity, screened ----------------------
def cmd_engine2():
    import stage416_hc as H
    import stage433_engine2 as E
    from stage417_decreasing import parse
    tally = Counter()
    for ys, ry, q in [(E.HOLD_Y, 6, 3), (E.COMP_Y, 13, 5)]:
        y = parse(ys)
        l = E.block(3, 2, y, ry); lp = E.block(5, 3, y, ry)
        Z, Zp = E.F(2, 2, y), E.F(4, 3, y)
        pairs = [('slot 0 vs d=%d' % d, l[0], lp[d], 1000) for d in range(1, q)]
        pairs.append(('Z vs Zp W', Z, H.app(Zp, E.W(2, y, Zp)), 1000))
        pairs += [('W-reading b=%d' % b, E.W(b, y, E.F(1, b, y)), E.W(b + 1, y, E.F(1, b + 1, y)), 20000)
                  for b in range(0, 3)]
        pairs.append(('F(2,1) vs F(1,1)', E.F(2, 1, y), E.F(1, 1, y), 20000))
        for tag, a, b, bud in pairs:
            r = screen_pair(H, a, b, bud)
            tally[r['cls']] += 1
            print(f"engine2 {ys} {tag}: {r['cls']} old={r['old']} new={r['new']}", flush=True)
    print(f"engine2: {dict(sorted(tally.items()))}", flush=True)


# --- committed records and the table -----------------------------------------------------------------------------
REC = os.path.join(HERE, 'prototypes', 'stage451', 'audit')


def _strip(x):
    if isinstance(x, dict):
        return {k: _strip(v) for k, v in x.items() if k != 'show'}
    if isinstance(x, list):
        return [_strip(v) for v in x]
    return x


def cmd_compact(inp, outp):
    """a run's JSONL without the item strings (gzip, mtime 0), for prototypes/stage451/audit/"""
    with gzip.GzipFile(outp, 'wb', mtime=0) as g:
        for line in open(inp):
            g.write((json.dumps(_strip(json.loads(line)), sort_keys=True) + '\n').encode())


def _load(name):
    path = os.path.join(REC, name)
    if not os.path.exists(path):
        return None
    with gzip.open(path, 'rt') as f:
        return [json.loads(l) for l in f]


def _nleaves(s):
    return s.count('S')


def summ_refuted12():
    """per (group, Stage 413 label): Stage 450 verdict x Stage 451 joined (committed records), and the screen"""
    import stage451_join as J
    rows = read_refuted12()
    grp = []
    for a, b, lab in rows:
        la, lb = sorted((_nleaves(a), _nleaves(b)))
        grp.append('<=11' if lb <= 11 else ('12,12' if la == 12 else 'cross<12,12'))
    v = {}
    with gzip.open(os.path.join(HERE, 'prototypes', 'stage451', 'v450_verdicts.tsv.gz'), 'rt') as f:
        for line in f:
            if line.startswith('#'):
                continue
            st, i, verd, *_ = line.rstrip('\n').split('\t')
            if st == 'refuted12':
                v[int(i)] = 'separated' if verd.startswith('separated') else verd
    joined = {r['i']: r['joined'] for r in J.load(os.path.join(HERE, 'prototypes', 'stage451', 'join_controls.jsonl.gz'))
              if r['set'] == 'refuted12'}
    scr = {r['i']: r['cls'] for r in (_load('buckets413.jsonl.gz') or [])}
    out = Counter()
    for i, (a, b, lab) in enumerate(rows):
        kind = lab.split('@')[0].split()[0]
        out[(grp[i], kind, 'v450=' + v[i], 'joined' if joined[i] else 'not-joined', scr.get(i, '-'))] += 1
    return out


def summ_screen(name):
    recs = _load(name)
    if recs is None:
        return None
    by = Counter()
    for r in recs:
        row = _nleaves(r['term'])
        if 'budget' in r:
            by[(row, 'BUDGET')] += 1
        for x in r['pairs']:
            nn = x['old'][0] == 'differs' and x['old'][2] == ['N'] and x['old'][3] == ['N']
            by[(row, x['cls'] + (' (N vs N)' if nn else ''))] += 1
            if x['cls'] != 'old-agrees' and x['old'][1] != x['node_recorded']:
                by[(row, 'node != recorded')] += 1
    return by


def summ_cand():
    recs = _load('cand416_12.jsonl.gz')
    if recs is None:
        return None
    by = Counter()
    for r in recs:
        row = _nleaves(r['term'])
        if 'budget' in r:
            by[(row, 'term BUDGET')] += 1; continue
        by[(row, 'term flagged')] += 1
        for c in r['cands']:
            by[(row, 'cand ' + c['stage'] + ' ' + (c['screen']['cls'] if 'screen' in c else 'OPEN'))] += 1
            if 'new_pair' in c:
                by[(row, 'cand corrected pair found')] += 1
    return by


def summ_cert(name):
    recs = _load(name)
    if recs is None:
        return None
    by = Counter()
    for r in recs:
        by[(_nleaves(r['term']), r['tag'].split()[0], r['verdict'] + ('' if r.get('rechecked', True) else ' NOT-RECHECKED'))] += 1
    return by


def summ_by_unit(cert_names, unit):
    """per unit (candidate or term): 'separated' if ANY of its pairs has a re-checked certificate in any of the
    given cert files (rounds 1, 2), else the best other verdict; unit(r) -> key or None"""
    best = {}
    rank = {'separated': 4, 'convertible': 3, 'undecided': 2, 'timeout': 1, 'skipped': 0, 'error': 0}
    for name in cert_names:
        for r in (_load(name) or []):
            k = unit(r)
            if k is None:
                continue
            v = r['verdict'] if r.get('rechecked', True) else 'NOT-RECHECKED'
            if k not in best or rank.get(v, -1) > rank.get(best[k], -1):
                best[k] = v
    return best


def _cand_unit(r):
    t = r['tag'].split()
    return (_nleaves(r['term']), r['term'], t[1], t[2])


def cmd_table():
    print(TABLE_HEAD)
    print('D. DATA (computed by `stage451_audit.py table` from the records; commands in C)')
    for title, d in (('refuted12 rows: (group, Stage 413 label, Stage 450 verdict, Stage 451 joiner, corrected-compare '
                      'screen) -> rows', summ_refuted12()),
                     ('Stage 416 lazy-periodic check recomputed <= 12: (leaves, item) -> count', summ_cand()),
                     ('cert on the cand416 separating pairs <= 11, round 1: (leaves, item, verdict) -> pairs', summ_cert('cert_cand416_11.jsonl.gz')),
                     ('the same, round 2 on the candidates left: (leaves, item, verdict) -> pairs', summ_cert('cert_cand416_11_r2.jsonl.gz')),
                     ('cert per Stage 416 candidate (s, p) <= 11 (any pair, rounds 1-2): (leaves, verdict) -> candidates',
                      Counter((k[0], v) for k, v in summ_by_unit(('cert_cand416_11.jsonl.gz', 'cert_cand416_11_r2.jsonl.gz'),
                                                                   _cand_unit).items())),
                     ('cert per Stage 422 separated term <= 12 (rounds 1-2): verdict -> terms',
                      Counter(summ_by_unit(('cert_deep12.jsonl.gz', 'cert_deep12_r2.jsonl.gz'),
                                           lambda r: r['term']).values())),
                     ('screen stage422_deep_16 SEPARATED pairs: (row, class) -> pairs', summ_screen('screen_deep.jsonl.gz')),
                     ('cert on the stage422_deep pairs of rows <= 12, round 1: (row, item, verdict) -> pairs', summ_cert('cert_deep12.jsonl.gz')),
                     ('the same, round 2 on the pairs left: (row, item, verdict) -> pairs', summ_cert('cert_deep12_r2.jsonl.gz')),
                     ('cert on a 1-in-375 sample of the stage422_deep pairs (round 1): (row, item, verdict) -> pairs',
                      summ_cert('cert_deep_sample.jsonl.gz')),
                     ('screen stage423_period1_16 pairs: (row, class) -> pairs', summ_screen('screen_period1.jsonl.gz')),
                     ('cert on the stage423_period1_16 pairs: (row, item, verdict) -> pairs', summ_cert('cert_period1.jsonl.gz')),
                     ('screen stage425_budget_16 pairs: (row, class) -> pairs', summ_screen('screen_budget.jsonl.gz')),
                     ('cert on the stage425_budget_16 pairs: (row, item, verdict) -> pairs', summ_cert('cert_budget.jsonl.gz'))):
        print('\n' + title + ':')
        if d is None:
            print('  (records not present)')
            continue
        for k, n in sorted(d.items(), key=lambda kv: tuple(str(x) for x in kv[0])):
            print('  %-110s %7d' % (k, n))
    for name in ('descent414.log', 'engine2.log'):
        path = os.path.join(REC, name)
        print('\n' + name + ':')
        print(open(path).read().rstrip() if os.path.exists(path) else '  (not present)')


TABLE_HEAD = r"""Stage 451 (Task 2): audit of claims resting on stage413_lazy.lazy_compare / stage416_hc.lazy_compare
=====================================================================================================

THE FLAW (P18, docs/rta97-p18-recon-2026-12-05.md (1c)). Both comparisons label a node with no hnf ('L', m), m = the
number of permanent items found within a fixed head-step horizon (120), capped at 12, and report 'differs' when only m
differs. m is the phase of the head run, not an INF property, so such a 'differs' is unsound: 17 Stage 413 pairs
'differ' that way and are CONVERTIBLE (Task 1: replayed common reducts, prototypes/stage451/join_resid.jsonl.gz).
THE FIX: stage413_lazy.lazy_compare_shared (new; the old function is kept, with a warning docstring, so committed
outputs stay reproducible) and its hash-consed port stage451_audit.hc_compare(shared=True): two L-nodes are compared on
their COMMON item prefix only. It agrees on the 17 to the full 600-node budget and still differs on certificate-
separated pairs (probes/test_stage451_audit.py, 5 tests).
THE SCREEN (exact): the two comparisons run the same breadth-first queue, so the corrected one returns the SAME first
difference exactly when the old first difference was not an L-vs-L count mismatch ('unaffected'); otherwise it goes on
('artefact-still-differs' at a later node, or 'artefact-agrees' to the budget = the old verdict was the artefact).
A screened verdict is still the old HEURISTIC (nf caps 3,000 steps / 400 leaves, 'no hnf' = none within 300 head
steps); only a DESC-GF certificate (stage450_gf, re-checked by stage449_desc.recheck) or a replayed join
(stage451_join) settles a pair. 'N vs N' (two different normal forms) is sound by confluence.

KERNEL-CHECKED LEAN THEOREMS ARE NOT AFFECTED by this audit: none uses lazy_compare (Lean never runs the Python
comparison). Theorems S / S' / S'' (sawtooth_no_recurrence, holdout_/companion_no_recurrence, rows12_16_no_recurrence),
Theorems B / C and the census-certificate lemmas IsStream.no_recurrence_of_not_joinable / _of_nf_ne stand as stated;
the audit only concerns Python evidence that fed the hypotheses of those lemmas.

Status key:  KERNEL = superseded by a kernel-checked theorem;  RECHECKED = settled by DESC-GF certificates / replayed
joins, either run now or Stage 450 certificates re-checked there (method, provenance and counts given);  SCREENED = the corrected comparison reproduces the verdict, still uncertified
heuristic;  UNVERIFIED = rests on lazy_compare, not re-checked;  FALSE = re-checking refuted the claim;
NOT-DEPENDENT = grep hit, but the claim does not rest on a lazy 'differs'.

A. DEPENDENCY LIST (grep lazy_compare / stage413_lazy / .node( / LZ_ in probes/*.py)
  stage413_lazy.py            defines lazy_compare (flawed; kept) and lazy_compare_shared (new)
  stage416_hc.py:245-264      the port (flawed; kept; corrected port = stage451_audit.hc_compare(shared=True))
  stage413_full.py:24,36      Stage 413 census triage ('separated by the lazy comparison' buckets)        -> claims 1-5
  stage413_refuted_check.py   'refuted => INF differs' consistency check                                  -> claims 2-4
  stage449_census.py:107-117  gen-refuted12 (the 'inf-differs@n' labels of prototypes/stage449/refuted12.txt) -> 1-4, 22
  stage414_descent.py:29      class membership by lazy 'agree' (a false 'differs' hides members)           -> claim 6
  stage414_minreps.py         imports lazy_compare, never calls it                                        -> claim 7
  stage416_verify.py:46       lazy-periodic check of coarse candidates (rows 10-16)                       -> 8, 12-16
  stage416_candidate.py:23    single-term deep examination (NOT imported: argv at import, unbounded BFS)  -> 8, 9
  stage422_deep.py:20         SEPARATED / OPEN verdicts of the lazy-periodic survivors (rows 12-16)        -> 9, 13-16
  stage422_fastfamily.py      normal-form inequality only (no lazy call)                                  -> 11
  stage423_family/pairs/period1.py, stage425_budget.py, stage425_jumps.py (emits pairs), stage427_p5_*,
  stage430_window/zcompare/towers.py, stage431_reading.py (H.node kinds)                                  -> 10-18
  stage433_engine2.py:136-144 + test_stage433_engine2.py:91-96 (reading sanity asserts 'differs')         -> claim 19
  stage434_certs / 437_templates / 441_unfold set HC_LZ_* only (no lazy verdict used)                     -> claim 20
  F6 / G7 / H8 scratch (not in repo)                                                                       -> 21, 23

B. CLAIMS
(file:line references are as of main b13364a)
 #  claim (as recorded)                                source (file:line)                     status        notes
--- -------------------------------------------------- -------------------------------------- ------------- -----------------------------------------------------
 1  Stage 413 <= 11: "18 separated by the lazy         CONJECTURES.md:10566-10568             RECHECKED     non-convertibility: 18/18 Stage 450 DESC-GF certificates
    comparison" (depth-4 collisions, INFs differ)      docs/rta97-notes.md:86-87              + SCREENED    (re-checked there; v450_verdicts). INF half: SCREENED,
                                                                                                            18/18 unaffected (heuristic; not the artefact).
 2  Stage 413 <= 11: "318 proved non-convertible";     CONJECTURES.md:10566-10570             RECHECKED     non-convertibility: 318/318 Stage 450 DESC-GF certificates
    "318/318 differ under the lazy comparison"         docs/rta97-notes.md:85-89              + SCREENED    (re-checked there; Stage 413's conv -> False was itself
    (necessity-theorem consistency check)                                                                   heuristic). INF half: SCREENED, 318/318 unaffected.
 3  Stage 413 = 12: 8,905 refuted, "EVERY ONE with a   CONJECTURES.md:10574-10579             RECHECKED     8,905/8,905 Stage 450 certificates; INF half SCREENED (8,850
    different INF"; 1,108 separated lazily; 32,855     docs/rta97-notes.md:91-96                            unaffected + 55 differ later). Of the 1,108: 1,100
    join; zero open                                                                          + FALSE (8)   certificate-separated, 8 CONVERTIBLE (replayed joins) --
                                                                                                            "separated" is FALSE for 8; they are INF-equal and join,
                                                                                                            so "zero open" stands and the join count becomes 32,863.
 4  Stage 414 cross-size <= 12: 12,625 refuted (each   CONJECTURES.md:10594-10597             RECHECKED     All 14,043 rows of prototypes/stage449/refuted12.txt
    with a different INF), 1,418 separated lazily,     docs/rta97-notes.md:96-100             + FALSE (17)  settled: 14,026 Stage 450 DESC-GF certificates (re-checked
                                                                                                            there; 13,965
    "14,043 ... with provably different INFs",         STATUS.md:581-582                                    round 1 + 61 round 2) + 17 CONVERTIBLE (Stage 451 joiner,
    51,806 ALL JOIN, zero open, C30 unrefuted <= 12                                                         replayed). Corrected screen: 1,383 + 18 inf-differs and
                                                                                                            12,569 + 56 refuted still differ; the 17 agree to 600.
                                                                                                            "1,418 separated" / "provably different INFs" is FALSE
                                                                                                            for 17 (11/12 leaves); INF-equal pairs <= 12 = 51,823,
                                                                                                            ALL convertible -- C30's <= 12 evidence is intact (17
                                                                                                            more supporting pairs), and its "refuted => INF differs"
                                                                                                            check holds under the corrected screen (heuristic).
 5  Stage 413 = 13 exact: 209,559 refuted ("each with  CONJECTURES.md:10600-10604             UNVERIFIED    No pair list is committed; regenerating = the 4 h 41 min
    a different INF"), 44,213 separated lazily,        docs/rta97-notes.md:102-113                          lefford census. The 154,420 joins are real (unaffected);
    154,420 ALL JOIN, zero open; cumulative 206,226 /  STATUS.md:581-582                                    the 44,213 lazy separations, the INF half of the 209,559,
    222,184                                                                                                  conv -> False, and so "zero open" at 13 rest on
                                                                                                            lazy_compare (expect a few artefacts, ~1.2 % at 12).
 6  Stage 414 induction scheme 2 FAILS at 10 leaves:   CONJECTURES.md:10589-10592             SCREENED      Re-run with lazy_compare_shared as the membership test
    0 of 501 head-divergent classes descend to         docs/rta97-notes.md:175-196                          (descent414 10 8 1, lefford): 0 / 501 again. Both
    smaller classes                                                                                          comparisons are heuristic here ('agree' = membership).
 7  Stage 414 induction scheme 1 FAILS at 9 leaves     CONJECTURES.md:10587-10588             NOT-DEPENDENT stage414_minreps imports lazy_compare but never calls it.
 8  Stage 416 (C31 evidence): no lazy-periodic stream  CONJECTURES.md:10638-10640             RECHECKED     Recomputed (cand416 12 24, lefford): 136 coarse-candidate
    among the no-hnf terms <= 11 leaves ("160 coarse   docs/rta97-notes.md:334-345            (partly)      terms <= 11 (203 candidates (s, p)) -- Stage 416's 160 =
    candidates, all separated, the deepest at lazy     STATUS.md:589-590                    + SCREENED      24 + 136 counts the <= 10 row twice, as does "4,984" =
    node 2,043")                                                                                            892 + 4,092 (the table rows are cumulative: 4,092 no-hnf
                                                                                                            terms <= 11). Screen: 187 candidates unaffected, 12 differ
                                                                                                            at a later node, 4 were artefact verdicts at the first
                                                                                                            pair and differ at a later pair; 3 terms reach the deep
                                                                                                            stage (period-3 family) and separate there. Certificates
                                                                                                            (joiner + DESC-GF, rounds 1-2, any pair): 155 of the 203 candidates have a
                                                                                                            certificate-separated pair (79 at round 1, 76 more at round
                                                                                                            2); 37 undecided or timed out at round 2, 11 skipped (an
                                                                                                            item > 1,200 leaves); 111 of the 136 terms have every
                                                                                                            candidate period certified.
                                                                                                            No candidate became a join (no periodic stream found).
 9  Stage 422: 12-leaf row, 29 lazy-periodic           CONJECTURES.md:10743-10752             RECHECKED 14  Screen: 25/25 unaffected (same first-difference nodes as
    survivors, "25 SEPARATED (1,289 ... 8,504)"        docs/rta97-notes.md:584-590            + SCREENED 11 recorded). Certificates: 14/25 certificate-separated (1 at round
                                                                                                            1, 13 at round 2); 11 undecided at round 2 (SCREENED only).
10  Stage 422/423: the 4 open period-4 terms           CONJECTURES.md:10756-10767             KERNEL        rows12_16_no_recurrence (Sawtooth2Terms.lean; Row12 =
    (jumps at 24,496 / 272,902); the wrapper period-1  docs/rta97-notes.md:603-641                          these 4 terms; the 13-leaf wrapper candidate is in Row13):
    candidate (separates at 51-1,899)                                                                        no engine recurrence for any start and period.
11  Over-budget terms, rows 12-16 (40 / 151 / 575 /    CONJECTURES.md:10760-10763,10785-10787 RECHECKED     Normal-form inequality (stage422_fastfamily): NOT-DEPENDENT
    2,158 / 7,994 cumulative), "all refuted for        10816, 10822-10823, 10879-10880       (13,911 +      (two different normal forms, sound by confluence; kernel
    periods 1-8"                                       docs/rta97-notes.md:630, 688-690       7,994 pairs)  IsStream.no_recurrence_of_nf_ne). Period 1 (stage423_period1):
                                                                                                            7,994/7,994 pairs certificate-separated. Budget closer
                                                                                                            (stage425_budget): 13,911 of 13,915 pairs certified; 4 left
                                                                                                            (3 undecided + 1 timeout; rows 15-16) are SCREENED only.
                                                                                                            Rows <= 12: all 40 terms fully certified.
12  Stage 423: "the 12-leaf row is closed" (no engine  CONJECTURES.md:10760-10763             SCREENED      = 9 + 10 + 11 + the verify-stage rejections of 651
    recurrence among the 16,822 no-hnf terms <= 12 at  docs/rta97-notes.md:619-631                          flagged terms (cand416 <= 12, 1,075 candidates (s, p):
    the examined starts and periods)                                                                         1,061 separated by the corrected screen, 20 of them only
                                                                                                            at a later pair; 14 OPEN = the 4 terms of claim 10,
                                                                                                            KERNEL). Certificates for the 12-leaf verify stage: not
                                                                                                            run (cost); <= 11 see 8.
13  Stage 425: 13-leaf row closed (102 separate in     CONJECTURES.md:10776-10791             KERNEL /      15 open: KERNEL (rows12_16_no_recurrence), incl. the new
    blocks; 15 open, 5 streams, 63,297 / 741,223;      docs/rta97-notes.md:660-708            SCREENED /    period-3 stream (741,223). Deep separations: SCREENED (all
    151 over budget)                                                                         UNVERIFIED    unaffected). Over budget: 11. Verify-stage rejections of
                                                                                                            the 2,730 candidates: UNVERIFIED (not recorded).
14  Stage 427: 14-leaf row closed (458 separate; 64    CONJECTURES.md:10803-10818             KERNEL /      Open terms incl. the period-5 stream: KERNEL
    open; period-5 pairs (25,30) 1,729, (45,50)        docs/rta97-notes.md:742-806            SCREENED /    (companion_no_recurrence, Theorem S'; rows12_16). Deep
    18,351, (26,31) 13,552,813; 575 over budget)                                             UNVERIFIED    separations SCREENED; over budget 11; verify stage
                                                                                                            UNVERIFIED.
15  Stage 428: 15-leaf row closed (1,875 separate;     CONJECTURES.md:10819-10834             KERNEL /      224 open incl. period-2 (43,361) and period-8 (34,522 /
    224 open; 2,158 over budget)                       docs/rta97-notes.md:807-861            SCREENED /    144): KERNEL (rows12_16_no_recurrence). Deep separations
                                                                                             UNVERIFIED    SCREENED; over budget 11 (1 pair timeout, 1 undecided);
                                                                                                            verify stage UNVERIFIED.
16  Stage 429: 16-leaf row closed; hold-out (42,45)    CONJECTURES.md:10879-10894             KERNEL /      794 open + hold-out: KERNEL (rows12_16_no_recurrence,
    separates at 609,297; "the recurrence route is     docs/rta97-notes.md:1027-1097          SCREENED /    holdout_no_recurrence). 7,501 deep separations (all rows
    exhausted through 16 leaves"                                                             UNVERIFIED    <= 16): SCREENED, 7,501/7,501 unaffected; a 1-in-375
                                                                                                            sample (21 pairs) at DESC-GF round 1: 3 certified, 18
                                                                                                            undecided (max_depth) -- certifying them is not cheap.
                                                                                                            Over budget 11. Verify-stage rejections of 158,455
                                                                                                            candidates: UNVERIFIED.
17  Stage 430: the sawtooth count is invisible to a    CONJECTURES.md:10836-10850             KERNEL        Theorem S (sawtooth_nonperiodic, sawtooth_no_recurrence)
    12-item window; a 40-item window separates at      docs/rta97-notes.md:862-909            + SCREENED    for T0. The recorded difference is hnf vs no-hnf (not the
    ~2,900 nodes; "the verdicts stand"                                                                      artefact type); "the verdicts stand": SCREENED (16 above).
18  Stage 424: the not-joinable contrapositive         CONJECTURES.md:10769-10774             (statement)   Correct as a dependency statement; this audit is its
    "inherits the necessity theorem and the hnf cap    docs/rta97-notes.md:643-659                          follow-up (the artefact was a third inheritance).
    from the lazy comparison"
19  Stage 433: reading sanity / x11 law (W-reading     docs/rta97-notes.md:1186-1191, 1245    KERNEL        Non-joinability: saw2_wreading / saw2_same_cycle and the
    depths 15, 415, 4,874, 54,609; 27, 171, 1,729,     probes/stage433_engine2.out            + SCREENED    holdout_ / companion_ instances (Theorem S'). The depths:
    18,351; same-cycle 9,333 / 8,553); test asserts    test_stage433_engine2.py:91-96                       16/16 test pairs unaffected (engine2.log).
20  Stage 434 recon: "all 2,648 failing slot pairs     CONJECTURES.md:10945-10952             UNVERIFIED    Scratch, not re-run (its own caveat names this flaw).
    separate concretely"                                                                                    Superseded in substance by the Stage 437-441 certificate
                                                                                                            census (twin-level 100 %, 38 y kernel-checked).
21  F6 / G7 twin census: "the non-normalising          CONJECTURES.md:11212-11215, 11264-11266 UNVERIFIED   Scratch (not in repo). A false 'differs' can only HIDE
    candidates were all separated at <= 9 lazy nodes"  docs/rta97-notes.md:2447-2450                        twins: "exactly one pair <= 12" may undercount.
22  Stage 449 / 450: "17 Stage 413 pairs non-          CONJECTURES.md:11823-11825,11926-11929 FALSE         All 17 CONVERTIBLE (Task 1: stage451_join witnesses,
    convertible modulo Stage 413's heuristic -- the    docs/rta97-notes.md:3289-3292                        replayed; join_resid.jsonl.gz). Their 'inf-differs@7/8'
    sharpest pressure on C36-GF"                       prototypes/stage449/refuted12.txt                    labels are the artefact (corrected compare: agree to 600).
23  H8 C31 deep spiral search (222,980,814 pairs, 0    CONJECTURES.md:11330-11345             NOT-DEPENDENT Its filters discard only on hnf-vs-divergent, arity, or
    survive depth 6)                                   docs/rta97-notes.md:2563-2600                        distinct normal forms -- never on an item count.

TALLY (23 claims; split claims counted once, by their weakest load-bearing part):
  KERNEL (wholly)                                    1   [10]
  KERNEL for non-joinability, figures SCREENED       2   [17, 19]
  RECHECKED non-convertibility, INF half SCREENED   2   [1, 2 (Stage 450 certificates, re-checked there)]
  RECHECKED, and FALSE in part                        2   [3, 4: the same 17 pairs (8 of them at 12 leaves)]
  RECHECKED in part, rest SCREENED                   3   [8 (155 / 203 candidates), 9 (14 / 25),
                                                          11 (21,905 of 21,909 pairs; 4 SCREENED)]
  SCREENED only                                      2   [6, 12]
  KERNEL / SCREENED / UNVERIFIED (row closures)      4   [13, 14, 15, 16: open terms kernel, deep separations
                                                          screened, over-budget certified, verify stage unverified]
  UNVERIFIED (rests on lazy_compare)                 3   [5, 20, 21]
  FALSE                                              1   [22]
  NOT-DEPENDENT                                      2   [7, 23]
  dependency statement                               1   [18]
  No claim turned FALSE except through the 17 P18 pairs (22; and 3/4 in part). No candidate stream, survivor pair or
  over-budget pair became a join; 0 certificates were rejected on re-check.

C. COMMANDS (records under probes/prototypes/stage451/audit/, compacted by `stage451_audit.py compact`; lefford
   ~/ccp/s451, poolguard.Pool, nothing left running). The compaction DROPS THE ITEM STRINGS, so the cert runs cannot
   be replayed from committed data alone: rerun the screen / cand416 command first (it rebuilds the items), then cert.
   The wall-clock guard (AUDIT_CERT_SEC) can only LOWER the separated counts (a 'timeout' pair might separate with more
   time); the soundness of each verdict is guard-independent (every 'separated' is a re-checked certificate).
  local  : python3 stage451_audit.py buckets413 OUT                      (also run on lefford, 227 s, single process)
  lefford: python3 stage451_audit.py screen stage423_period1_16.out period1 1 12 OUT     (39 s)
           python3 stage451_audit.py screen stage425_budget_16.out budget 1 12 OUT       (49 s)
           python3 stage451_audit.py screen stage422_deep_16.out deep 1 24 OUT           (1,609 s)
           python3 stage451_audit.py cand416 12 24 OUT                                    (3,586 s)
           python3 stage451_audit.py descent414 10 8 1                                    (1,827 s)
           AUDIT_CERT_SEC=900 python3 stage451_audit.py cert IN OUT 1 1200 W     (period1: 1,892 s, W 8, no guard;
                     budget: two runs, 2,881 + 11,034 pairs, W 8; cand416 <= 11: 1,179 s, W 24; deep <= 12: 326 s)
           AUDIT_CERT_SEC=1800 python3 stage451_audit.py cert IN OUT 2 1200 22   (round 2 on what round 1 left)
  local  : python3 stage451_audit.py engine2 ; python3 stage451_audit.py cert <sample> OUT 1 1200 (deep sample)
           python3 stage451_audit.py table > stage451_audit.out
  tests  : python3 -m pytest -q test_stage451_audit.py   (5 passed, 8.5 s, peak 205 MB; all 17 pairs in both 17-tests)
"""


def main(argv):
    if argv[:1] == ['cand416'] and len(argv) == 4:
        return cmd_cand416(int(argv[1]), int(argv[2]), argv[3])
    if argv[:1] == ['buckets413'] and len(argv) == 2:
        return cmd_buckets413(argv[1])
    if argv[:1] == ['descent414'] and len(argv) == 4:
        return cmd_descent414(int(argv[1]), int(argv[2]), int(argv[3]))
    if argv[:1] == ['engine2'] and len(argv) == 1:
        return cmd_engine2()
    if argv[:1] == ['compact'] and len(argv) == 3:
        return cmd_compact(argv[1], argv[2])
    if argv[:1] == ['table'] and len(argv) == 1:
        return cmd_table()
    if argv[:1] == ['cert'] and len(argv) in (3, 4, 5, 6):
        return cmd_cert(argv[1], argv[2], *(int(x) for x in argv[3:]))
    if argv[:1] == ['screen'] and len(argv) == 6:
        return cmd_screen(argv[1], argv[2], int(argv[3]), int(argv[4]), argv[5])
    sys.exit('usage: see the header of stage451_audit.py')


if __name__ == '__main__':
    main(sys.argv[1:])
