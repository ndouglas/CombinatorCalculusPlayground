# c3 (D): convert rotated parameter-sharing templates into the PLAIN context-tower language (a3_dt: one independent
# height per hole, single-hole split -- Stage 437's language with the layer f generalised to a context C), and check
# them with a3_dt.closure.  A parameter p whose holes all share one (C, b) becomes ONE hole t_p at the least offset;
# a hole at offset c is written C^(c - cmin)[t_p] (Stage 438's offset sharing, with contexts).  Returns None when some
# parameter has holes over two different (C, b) (then real parameter sharing would be needed).
import sys, json, collections, signal, random
from c3_lib import *
import c3_rot as R
from c3_fast import eq
import a3_dt as DT
BOX = DT.BOX

def _m(p, s, th, tab, tows):          # a3_dt._m with DAG-aware equality (logic unchanged)
    if not isinstance(p, tuple):
        if p in tows:
            if p in th:
                if eq(th[p], s):
                    yield th
                return
            Cp, b = DT.norm(tows[p])
            for th1 in DT._mtow(Cp, b, s, th, tab, tows, 0):
                if p in th1:
                    if eq(th1[p], s):
                        yield th1
                else:
                    th2 = dict(th1); th2[p] = s
                    yield th2
            return
        if DT.is_hole(p) or p == BOX:
            if p in th:
                if eq(th[p], s):
                    yield th
                return
            th2 = dict(th); th2[p] = s
            yield th2
            return
        if p == s:
            yield th
        return
    if isinstance(s, tuple):
        for th1 in _m(p[1], s[1], th, tab, tows):
            yield from _m(p[2], s[2], th1, tab, tows)
DT._m = _m

def convert(Tm):
    core, tows = Tm
    byp = collections.defaultdict(list)
    for h, (Cp, b, p, c) in tows.items():
        byp[p].append((h, Cp, b, c))
    m, new = {}, {}
    for p, hs in byp.items():
        h0, C0, b0, _ = hs[0]
        if any(not (eq(Cp, C0) and eq(b, b0)) for _, Cp, b, _ in hs):
            return None
        cmin = min(c for *_, c in hs)
        t = min(hs, key=lambda x: x[3])[0]
        new[t] = (C0, b0)
        for h, Cp, b, c in hs:
            u = t
            for _ in range(c - cmin):
                u = PT.plug(Cp, u)
            if h != t:
                m[h] = u
    core = PT.subst(core, m)
    return core, {h: ('ctx', PT.subst(Cp, m), PT.subst(b, m)) for h, (Cp, b) in new.items()}

def run(k, N=80):
    res, why = build_Ts(TERMS[k][1], R.build_rot)
    if res is None:
        return {'why': why}
    Ts0, _ = res
    if len(Ts0) > CAP:
        return {'why': 'too-many', 'nT': len(Ts0)}
    Ts = [convert(Tm) for Tm in Ts0]
    if any(t is None for t in Ts):
        return {'why': 'needs-param-sharing'}
    rs = [DT.closure(Ts, i, N) for i in range(len(Ts))]
    if not all(r[0] for r in rs):
        return {'why': 'not-closed ' + str(dict(collections.Counter(r[1] for r in rs if not r[0]))), 'nT': len(Ts)}
    maxn = max(r[1][0] for r in rs)
    e = DT.entry(Ts, C.sym_parse(TERMS[k][1]))
    if e is None:
        return {'why': 'no-entry'}
    # concrete validation: random independent heights per hole, shape holes random
    rnd = random.Random(k); vf = 0
    for core, tows in Ts:
        for _ in range(4):
            val = {h: rnd.choice((2, 2, 3, 4, 5, 7)) for h in tows}
            mm = {}
            for _r in range(len(tows) + 2):
                for h, (_, Cp, b) in tows.items():
                    Cp2, u = PT.subst(Cp, mm), PT.subst(b, mm)
                    for _i in range(val[h]):
                        u = PT.plug(Cp2, u)
                    mm[h] = u
            u = PT.subst(core, mm)
            sh_ = {a for a in T.atoms_of(u, set()) if T.is_hole(a)}
            u = C.sym_app(PT.subst(u, {a: rnd.choice(('S', ('app', 'S', 'S'), 'c' + a)) for a in sh_}), 'b0', 'b1')
            good = False
            for _n in range(maxn + 2):
                u = C.sym_head_step(u)
                if u is None:
                    break
                if any(DT.match_template(T2, (u, {})) is not None for T2 in Ts):
                    good = True; break
            vf += not good
    return {'ok': True, 'why': None, 'nT': len(Ts), 'maxn': maxn, 'branches': max(r[1][2] for r in rs),
            'n0': e[0], 'vfail': vf, 'holes': max(len(t[1]) for t in Ts)}

CAP = 80
if __name__ == '__main__':
    import time, resource
    ks = [int(x) for x in sys.argv[1].split(',')]; assert len(ks) <= 50
    if len(sys.argv) > 3:
        CAP = int(sys.argv[3])
    signal.signal(signal.SIGALRM, T._alarm)
    with open(sys.argv[2], 'a') as f:
        for k in ks:
            t0 = time.time(); signal.alarm(60)
            try:
                rec = run(k)
            except T.Timeout:
                rec = {'why': 'timeout'}
            except Exception as ex:
                rec = {'why': 'error ' + repr(ex)[:100]}
            signal.alarm(0)
            rec.update(k=k, sec=round(time.time() - t0, 2), rss=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
            rec.setdefault('ok', False)
            f.write(json.dumps(rec) + '\n'); f.flush()
