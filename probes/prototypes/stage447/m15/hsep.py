# Compositional C33' separator: head-normalise both sides; equal hnf arity -> recurse on components
# (a separation of one component pair lifts: {S w v : w in L} is closed when L is); different arity -> separated
# by the hnf-shape sets; otherwise G0 / value ladder on the (reduced) pair.  Sound for non-joinability.
from lib import *
from sep import ladder
def hnf(t, cap=3000, maxspine=2000):
    for k in range(cap):
        h, args = spine(t)
        if len(args) < 3: return t, k
        if len(args) > maxspine: return None, k
        t = head_step(t)
    return None, cap
def base(t1, t2, tmax):
    v, lev, log = gladder(t1, t2, hs=(0, 1), tmax=tmax)
    if v == 'SEP':
        return ('SEP', lev, [x for x in log if x[0] == lev][0][2])
    v, lev, log = ladder(t1, t2, maxst=3000, tmax=tmax, levels=['K2W', 'K2Wall', 'K3Wall'])
    if v == 'SEP':
        return ('SEP', lev, [x for x in log if x[0] == lev][0][2])
    return None
_memo = {}
_budget = [0.0]
def hsep(t1, t2, depth=0, maxdepth=60, tmax=3, use_base=True, budget=60):
    if depth == 0: _memo.clear(); _budget[0] = time.time() + budget
    if t1 == t2: return ('SAME',)
    key = (t1, t2)
    if key in _memo: return _memo[key]
    _memo[key] = ('FAIL-cycle', depth)
    r = _hsep(t1, t2, depth, maxdepth, tmax, use_base)
    _memo[key] = r
    return r
def _hsep(t1, t2, depth, maxdepth, tmax, use_base):
    if time.time() > _budget[0]: return ('FAIL-budget', depth)
    u1, _ = hnf(t1); u2, _ = hnf(t2)
    if u1 is None or u2 is None:
        if use_base and use_base != 'every':
            r = base(t1, t2, tmax)
            if r: return r + (depth,)
        return ('FAIL-nohnf', depth)
    a1 = spine(u1)[1]; a2 = spine(u2)[1]
    if len(a1) != len(a2): return ('SEP', 'shape', 1, depth)
    if not a1: return ('SAME',)
    if depth >= maxdepth: return ('FAIL-depth', depth)
    if use_base == 'every' and depth > 0:
        r = base(t1, t2, tmax)
        if r: return r + (depth,)
    for x, y in zip(a1, a2):
        if x == y: continue
        r = hsep(x, y, depth + 1, maxdepth, tmax, use_base)
        if r[0] == 'SEP': return r
    if use_base and depth == 0:
        r = base(t1, t2, tmax)
        if r: return r + (depth,)
    return ('FAIL', depth)
