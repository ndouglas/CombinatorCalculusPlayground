# generic application rule: app(f, a) with f a (small) normal form such that f V (V an opaque variable) has a
# leftmost-outermost normal form n(V) within caps -> rewrite to n(a) by the same paths (valid for every a).
import sys
from base import *
import join as J
import stage447_sep as P
V = ('V',)
def _isapp(t): return isinstance(t, tuple) and len(t) == 2
def _isred(t): return _isapp(t) and _isapp(t[0]) and _isapp(t[0][0]) and t[0][0][0] == 'S'
def _lop(t, p=''):
    if not _isapp(t): return None
    if _isred(t): return p
    r = _lop(t[0], p + 'L')
    return r if r is not None else _lop(t[1], p + 'R')
def _st(t, p):
    if p == '': x, y, z = t[0][0][1], t[0][1], t[1]; return ((x, z), (y, z))
    return (_st(t[0], p[1:]), t[1]) if p[0] == 'L' else (t[0], _st(t[1], p[1:]))
def _sz(t): return 1 if not _isapp(t) else _sz(t[0]) + _sz(t[1])
def to447(t): return 'S' if t == 0 else (to447(fun(t)), to447(arg(t)))
_rule = {}
def rule(f):
    if f in _rule: return _rule[f]
    r = None
    if size(f) <= 40 and J.nf(f) == f:
        t = (to447(f), V); paths = []
        for _ in range(200):
            p = _lop(t)
            if p is None:
                r = (t, paths) if paths else None; break
            t = _st(t, p); paths.append(p)
            if _sz(t) > 400: break
    _rule[f] = r; return r
def inst(n, a):
    if n == V: return a
    if n == 'S': return 0
    return app(inst(n[0], a), inst(n[1], a))
def tw(t, p, steps, memo):
    if t == 0: return 0
    f, a = fun(t), arg(t)
    f2 = tw(f, p + 'L', steps, memo); a2 = tw(a, p + 'R', steps, memo)
    r = rule(f2)
    if r is not None:
        steps.extend(p + q for q in r[1]); return inst(r[0], a2)
    return app(f2, a2)
def setup(): _rule.clear()
