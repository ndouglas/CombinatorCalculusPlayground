# c3: ROTATION canonicalisation of context towers.  If C = F[G] with F a one-hole LINEAR prefix (a chain of
# application nodes whose other side is hole-free) and the base is b = F[b'], then
#     C^j[b] = F[(G o F)^j[b']]        for every j      (pure re-expression: same instances, same height)
# so the tower hole h over (C, b, p, c) is replaced by F[h'] with h' over (G o F, b', p, c); holes with equal
# (C, b, p, c) are merged (under the parameter semantics they are equal anyway).  Rotation peels one F-layer at a time
# while the base factors; it terminates because the base shrinks.
from c3_lib import *
from c3_fast import eq
BOX = PT.BOX

def has_box(t, memo=None):
    memo = {} if memo is None else memo
    if t == BOX:
        return True
    if not isinstance(t, tuple):
        return False
    r = memo.get(id(t))
    if r is None:
        r = memo[id(t)] = has_box(t[1], memo) or has_box(t[2], memo)
    return r

def rotate(Cp, b):
    """-> (F as a list of layers ('L', a) = app(a, .) / ('R', a) = app(., a), outermost first; C', b')"""
    F = []
    while isinstance(Cp, tuple) and isinstance(b, tuple):
        l, r = Cp[1], Cp[2]
        if not has_box(l) and has_box(r) and eq(b[1], l):
            F.append(('L', l)); Cp = PT.subst(r, {BOX: ('app', l, BOX)}); b = b[2]
        elif not has_box(r) and has_box(l) and eq(b[2], r):
            F.append(('R', r)); Cp = PT.subst(l, {BOX: ('app', BOX, r)}); b = b[1]
        else:
            break
    return F, Cp, b

def wrap(F, u):
    for side, a in reversed(F):
        u = ('app', a, u) if side == 'L' else ('app', u, a)
    return u

def canon(Tm):
    if Tm is None:
        return None
    core, tows = Tm
    tows = dict(tows)
    nxt = PT.next_index((core, tows)) + 1000
    for _ in range(8):
        m, new = {}, {}
        key2h = {(repr(e[0]), repr(e[1]), e[2], e[3]): h for h, e in tows.items()}
        for h, (Cp, b, p, c) in tows.items():
            F, C2, b2 = rotate(Cp, b)
            if not F:
                continue
            key = (repr(C2), repr(b2), p, c)
            h2 = key2h.get(key)
            if h2 is None:
                h2 = 't%d' % nxt; nxt += 1
                key2h[key] = h2; new[h2] = (C2, b2, p, c)
            m[h] = wrap(F, h2)
        # merge holes with identical entries (no rotation needed)
        seen = {}
        for h, e in list(tows.items()):
            if h in m:
                continue
            key = (repr(e[0]), repr(e[1]), e[2], e[3])
            if key in seen and seen[key] != h:
                m[h] = seen[key]
            else:
                seen[key] = h
        if not m:
            break
        tows.update(new)
        for h in m:
            tows.pop(h, None)
        core = PT.subst(core, m)
        tows = {h: (PT.subst(e[0], m), PT.subst(e[1], m), e[2], e[3]) for h, e in tows.items()}
    # drop unused tower holes
    used = set()
    T.atoms_of(core, used)
    changed = True
    while changed:
        changed = False
        for h, e in tows.items():
            if h in used:
                a = set(); T.atoms_of(e[0], a); T.atoms_of(e[1], a)
                if not a <= used:
                    used |= a; changed = True
    tows = {h: e for h, e in tows.items() if h in used}
    return core, tows

def build_rot(sk, rows):
    return canon(PT.build(sk, rows))
