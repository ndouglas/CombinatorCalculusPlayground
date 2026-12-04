# c3: DAG-aware structural equality for the a3_pt matcher (the original `==` on duplicating towers is
# tree-exponential when the two sides are equal but not the same object).  Patches a3_pt._m in place; the matcher's
# logic is unchanged (only the equality tests go through eq()).
import sys
from c3_lib import PT, T
sys.setrecursionlimit(20000)
BOX, _MISSING = PT.BOX, PT._MISSING
EQ = {}

def eq(a, b):
    if a is b:
        return True
    if not isinstance(a, tuple) or not isinstance(b, tuple):
        return a == b
    key = (id(a), id(b))
    r = EQ.get(key)
    if r is not None:
        return r[2]
    res = eq(a[1], b[1]) and eq(a[2], b[2])
    EQ[key] = (a, b, res)          # keeps a, b alive: ids stay valid while cached
    return res

def _m(p, s, th, tab, tows):
    if len(EQ) > 500_000:
        EQ.clear()
    if not isinstance(p, tuple):
        if p in tows:
            if p in th:
                if eq(th[p], s):
                    yield th
                return
            Cp, b, prm, c = tows[p]
            for th1, hexp in PT._mtow(Cp, b, s, th, tab, tows, 0):
                if hexp[0] == 's':
                    val = ('s', hexp[1], hexp[2] - c)
                    if val[2] < 0:
                        continue
                else:
                    val = ('c', hexp[1] - c)
                    if val[1] < 2:
                        continue
                th2 = PT._bindp(th1, prm, val)
                if th2 is None:
                    continue
                if p in th2:
                    if eq(th2[p], s):
                        yield th2
                else:
                    th3 = dict(th2); th3[p] = s
                    yield th3
            return
        if T.is_hole(p) or p == BOX:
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

PT._m = _m
