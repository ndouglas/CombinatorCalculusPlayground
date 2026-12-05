# The Good grammar (marked terms; blocks Q_j atoms) and the 10-case peel, written to mirror the Lean design.
from tk import *
QMAX = 600
AB = Abbr(QMAX)
QIDX = {q: i for i, q in enumerate(AB.Q)}
T = AB.T; SS = A(S, S)
def Q(j): return AB.Q[j]
def bspine(t):
    args = []
    while True:
        if t in QIDX: h = ('Q', QIDX[t]); break
        if isinstance(t, str): h = t; break
        args.append(t[1]); t = t[0]
    return h, args[::-1]
def isblk(t): return t in QIDX
def GQ(t):
    """Q-headed with >= 1 arg, first arg QH, other args Good"""
    h, a = bspine(t)
    return isinstance(h, tuple) and len(a) >= 1 and QH(a[0]) and all(Good(r) for r in a[1:])
def QH(t): return isblk(t) or GQ(t)
def Tform(t):
    """T x c r..., x GQ (non-block), c GQ, r Good; returns (x, c, rs) or None"""
    h, a = bspine(t)
    if h == 'S' and len(a) >= 3 and a[0] == SS and GQ(a[1]) and GQ(a[2]) and all(Good(r) for r in a[3:]):
        return a[1], a[2], a[3:]
    return None
def Yact(u):
    """argument of an applied Y: GQ, or T x c (exactly, x GQ)"""
    if GQ(u): return True
    f = Tform(u); return f is not None and len(f[2]) == 0
_good = {}
def Good(t):
    r = _good.get(t)
    if r is not None: return r
    if unapplied(t) == 0: r = True
    else:
        h, a = bspine(t)
        if h == 'S' and len(a) <= 2: r = all(Good(x) for x in a)
        elif h == 'S': r = Tform(t) is not None
        elif isinstance(h, tuple): r = GQ(t)
        elif h == 'Y': r = len(a) >= 1 and Yact(a[0]) and all(Good(x) for x in a[1:])
        else: r = False
    _good[t] = r; return r
def heads(t, k):
    for _ in range(k): t = head_step(t)
    return t
def peel(D):
    """returns (case, steps, D', kind, data): D ->delta^steps D' (head steps), kind 'J'|'hnf'|'split'"""
    if unapplied(D) == 0: return ('1J', 0, D, 'J', None)
    h, a = bspine(D)
    if h == 'S' and len(a) <= 2: return ('2S', 0, D, 'hnf', a)
    if h == 'S':
        x, c, rs = Tform(D)
        if not rs:
            D2 = A(A(S, A(x, c)), A(c, A(x, c)))
            return ('3T', 2, D2, 'hnf', [A(x, c), A(c, A(x, c))])
        r1 = rs[0]
        D2 = mk(A(A(A(x, c), r1), A(A(c, A(x, c)), r1)), rs[1:])
        sub = peel(D2); assert sub[0].startswith('7'), sub[0]
        return ('4T+' + sub[0], 3 + sub[1], sub[2], sub[3], sub[4])
    if isinstance(h, tuple):
        j = h[1]; x = a[0]; rs = a[1:]
        if j >= 1 and not rs:
            q = A(Q(j - 1), x)
            return ('5Q', 2, A(A(S, q), A(x, q)), 'hnf', [q, A(x, q)])
        if j >= 1 and len(rs) == 1:
            q = A(Q(j - 1), x); r = rs[0]
            E = A(q, r); c = A(A(x, q), r)
            return ('6Q', 3, A(E, c), 'split', (E, c))
        if rs:
            return ('7Q', 0, D, 'split', (D[0], D[1]))
        # j == 0, Q0 x
        c0 = A(x, A(T, x)); u = A(A(T, x), c0); v = A(c0, u)
        return ('8Q0', 4, A(A('Y', u), v), 'split', (A('Y', u), v))
    if h == 'Y':
        if len(a) >= 2: return ('9Y', 0, D, 'split', (D[0], D[1]))
        u = a[0]; D2 = twinN(u)
        sub = peel(D2)
        return ('10Y+' + sub[0], 1 + sub[1], sub[2], sub[3], sub[4])
    raise ValueError('not Good')
# NoHnf class P (delta-world description of split heads E)
def Pform(E):
    h, a = bspine(E)
    if isinstance(h, tuple): return len(a) >= 1 and QH(a[0]) and (h[1] == 0 or len(a) >= 2) and all(Good(r) for r in a[1:])
    if h == 'Y': return len(a) >= 1 and Yact(a[0])
    if h == 'S':   # T x c r.., >= 1 r
        f = Tform(E); return f is not None and len(f[2]) >= 1
    return False
