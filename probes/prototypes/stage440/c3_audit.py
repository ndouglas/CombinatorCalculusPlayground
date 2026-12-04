# c3 (C/D): audit the closed plain context-tower sets: (1) BOX leak -- an accepted match binding a hole to a term that
# contains the reserved BOX atom (the a3_dt source-hole case could do this; Lean must forbid it); (2) TREE sizes (Lean's
# STerm is a tree, not a DAG): total and largest template.  usage: c3_audit.py k1,... OUT.jsonl
import sys, json, signal, collections
from c3_lib import *
import c3_rot as R
import c3_dtconv as DC
DT = DC.DT
from c3_fast import eq
LEAK = [0]
def has_box(t, memo):
    if t == DT.BOX: return True
    if not isinstance(t, tuple): return False
    r = memo.get(id(t))
    if r is None:
        r = memo[id(t)] = has_box(t[1], memo) or has_box(t[2], memo)
    return r
_omt = DT.match_template
def match_template(Tm, state, theta=None):
    core, tows = Tm
    t, tab = state
    ch, cargs = C.sym_spine(core); h, a = C.sym_spine(t)
    if ch != 'S' or h != 'S' or len(a) < len(cargs):
        return None
    def go(i, th):
        if i == len(cargs):
            yield th; return
        for th1 in DT._m(cargs[i], a[i], th, tab, tows):
            yield from go(i + 1, th1)
    memo = {}
    for th in go(0, {}):
        if all(k in th for k in tows):
            if any(k != DT.BOX and has_box(v, memo) for k, v in th.items()):
                LEAK[0] += 1; continue          # refuse leaking matches (the sound matcher)
            return th, a[len(cargs):]
    return None
DT.match_template = match_template
signal.signal(signal.SIGALRM, T._alarm)
with open(sys.argv[2], 'a') as f:
    for k in [int(x) for x in sys.argv[1].split(',')]:
        LEAK[0] = 0; signal.alarm(60)
        try:
            (Ts0, _), why = build_Ts(TERMS[k][1], R.build_rot)
            Ts = [DC.convert(Tm) for Tm in Ts0]
            ok = all(DT.closure(Ts, i, 80)[0] for i in range(len(Ts)))
            sizes = []
            for core, tows in Ts:
                m = {}
                sizes.append(tsize(core, m) + sum(tsize(e[1], m) + tsize(e[2], m) for e in tows.values()))
            rec = {'k': k, 'closed_strict': ok, 'leaks_refused': LEAK[0], 'tree_total': sum(sizes), 'tree_max': max(sizes)}
        except T.Timeout:
            rec = {'k': k, 'why': 'timeout'}
        signal.alarm(0)
        f.write(json.dumps(rec) + '\n'); f.flush()
