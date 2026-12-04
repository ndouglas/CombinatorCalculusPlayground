# c3 (C): y-level gain on the 183 (stage439_rerun224 'fail' rows) with the Stage 437/439 twin (certify3, unchanged
# search and check_cert) and the oracle falling back, for NOT-TOWER-REGULAR sides only, to the c3 prototype
# (context towers + parameter sharing + rotation canonicalisation; checked by the a3_pt closure, entry by a3_pt.entry,
# concretely validated).  Prototype witnesses carry 'proto': True; e_kind / minimise / wit_summary are routed to the
# prototype for them.  usage: c3_yrun.py START COUNT OUT.jsonl   (<= 50 y per process)
import sys, os, json, time, random, resource, signal, collections
from c3_lib import *
import c3_rot as R
import c3_run as RUN
import c3_dtconv as DC
DT = DC.DT
CAP = int(os.environ.get("C3_CAP", 120))
T7 = T
LOG = []
_PCHK = {}

def proto_checked(Ts, N):
    key = id(Ts)
    r = _PCHK.get(key)
    if r is None:
        r = _PCHK[key] = (Ts, all(DT.closure(Ts, i, N)[0] for i in range(len(Ts))))
    return r[1]

def proto_witness(tstr):
    """the c3 witness in the PLAIN context-tower language (rotated, converted; a3_dt checker), concretely validated"""
    res, why = build_Ts(tstr, R.build_rot)
    if res is None:
        return None, why
    Ts0, _ = res
    if len(Ts0) > CAP:
        return None, 'too-many'
    Ts = [DC.convert(Tm) for Tm in Ts0]
    if any(t is None for t in Ts):
        return None, 'needs-param-sharing'
    rs = [DT.closure(Ts, i, RUN.N) for i in range(len(Ts))]
    if not all(r[0] for r in rs):
        return None, 'not-closed ' + str(dict(collections.Counter(r[1] for r in rs if not r[0])))
    N = max(r[1][0] for r in rs) + 1
    if not all(DT.closure(Ts, i, N)[0] for i in range(len(Ts))):
        N = RUN.N
    e = DT.entry(Ts, C.sym_parse(tstr))
    if e is None:
        return None, 'no-entry'
    n0, j = e
    return {'Ts': Ts, 'N': N, 'n0': n0, 'i': j, 'm': len(C.sym_spine(Ts[j][0])[1]), 'proto': True, 'mode': 'c3'}, None

PROTO_SEC = 15
def guarded(tstr):
    """proto_witness under its own alarm (<= PROTO_SEC), restoring the per-y alarm afterwards"""
    rem = signal.alarm(0)
    t0 = time.time()
    if rem and rem <= 1:
        raise T7.Timeout()
    signal.alarm(min(PROTO_SEC, rem - 1) if rem else PROTO_SEC)
    try:
        return proto_witness(tstr)
    except T7.Timeout:
        if rem and time.time() - t0 >= rem - 1:
            raise
        return None, 'proto-timeout'
    finally:
        signal.alarm(0)
        if rem:
            left = rem - int(time.time() - t0)
            if left <= 0:
                raise T7.Timeout()
            signal.alarm(left)

_orig_raw = T7.raw_witness
def raw_witness(t, ysym=None):
    before = dict(T7.STATS)
    w = _orig_raw(t, ysym)
    out = [k for k in T7.STATS if T7.STATS[k] != before.get(k, 0)]
    rec = {'out': out[0] if out else '?'}
    if w is None and rec['out'] == 'not-tower-regular':
        w2, why = guarded(show_sym(t))
        rec['c3'] = why or 'ok'
        if w2 is not None:
            rec.update(nT=len(w2['Ts']), N=w2['N'], n0=w2['n0'])
            T7.STATS['c3-witness'] += 1
            w = w2
    LOG.append(rec)
    return w
T7.raw_witness = raw_witness

_orig_ek = T7.e_kind
def e_kind(t, w):
    if not w.get('proto'):
        return _orig_ek(t, w)
    Ts, N, n0, i, m = w['Ts'], w['N'], w['n0'], w['i'], w['m']
    if not (0 <= i < len(Ts)) or len(C.sym_spine(Ts[i][0])[1]) != m or not proto_checked(Ts, N):
        return None
    u = t
    for _ in range(n0):
        u = C.sym_head_step(u)
        if u is None:
            return None
    h, a = C.sym_spine(u)
    if len(a) < m:
        return None
    eng = C.sym_app(h, *a[:m])
    if DT.match_template(Ts[i], (eng, {})) is None:
        return None
    return ('ediv', eng, a[m:], w)
T7.e_kind = e_kind

_orig_min = T7.minimise_witness
def minimise_witness(w):
    if w.get('proto'):
        return w                       # not minimised (the whole closed set)
    wm = _orig_min(w)
    while not T7.check_templates(wm['Ts'], wm['N']) and wm['N'] < 80:
        wm = dict(wm, N=wm['N'] + 1)
    return wm
T7.minimise_witness = minimise_witness

_orig_ws = T7.wit_summary
def wit_summary(w):
    if not w.get('proto'):
        return _orig_ws(w)
    return {'nT': len(w['Ts']), 'N': w['N'], 'n0': w['n0'], 'm': w['m'], 'mode': 'c3',
            'holes': max(len(Tm[1]) for Tm in w['Ts'])}
T7.wit_summary = wit_summary

def main():
    a, b, outf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    assert b <= 50
    rs = [json.loads(l) for l in open(os.path.join(os.path.dirname(T7.__file__), 'stage439_rerun224.jsonl'))]
    fails = [r for r in rs if r['status'] == 'fail']
    signal.signal(signal.SIGALRM, T7._alarm)
    with open(outf, 'a') as f:
        for k in range(a, min(a + b, len(fails))):
            r = fails[k]
            T7.reset_caches(); LOG.clear(); _PCHK.clear()
            t0 = time.time(); signal.alarm(120)
            ws, via = [], None
            try:
                res = T7.certify3(r['y']); via = res['via']
                ws = [T7.wit_summary(w) for w in res.get('witnesses', [])]
            except T7.Timeout:
                via = 'timeout'
            except AssertionError as e:
                via = 'assert:' + str(e)[:100]
            signal.alarm(0)
            rec = {'k': k, 'i': r['i'], 'i437': r.get('i437'), 'y': r['y'], 'n': r['n'], 'q': r['q'], 'via': via,
                   'witnesses': ws, 'calls': LOG[:], 'stats': dict(T7.STATS), 'sec': round(time.time() - t0, 2),
                   'rss': round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20)}
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(k, r['i'], r['q'], via, len(ws), rec['sec'], rec['rss'], flush=True)

if __name__ == '__main__':
    main()
