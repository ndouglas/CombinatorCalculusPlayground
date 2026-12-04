# a3 prototype: CONTEXT TOWERS (duplicating towers).  A tower hole h is listed with ('ctx', C, b): C a pattern in
# which the reserved atom BOX may occur several times; coherent valuation: rho h = (u |-> rho C[BOX := u])^[k] (rho b),
# k >= 2.  Stage 437's towers are the special case C = f BOX.  This module generalises the Stage 437 twin's matcher,
# split and closure check (everything else unchanged) and provides an extractor from the D1 abstraction (a3_dup).
# It is a Python prototype only; nothing here is mirrored in Lean.
import sys, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a3_lib as L
import a3_dup as DU
import a3_abs2 as A2
T, C = L.T, L.C
A = C.sym_app
BOX = 'B'
MAX_BRANCH = 256
_MISSING = object()

def norm(e):
    """a table entry as (C, b): Stage 437's (f, b) is the context f BOX"""
    if len(e) == 3:
        return e[1], e[2]
    return A(e[0], BOX), e[1]

def plug(Cp, u):
    if Cp == BOX:
        return u
    if not isinstance(Cp, tuple):
        return Cp
    return ('app', plug(Cp[1], u), plug(Cp[2], u))

def is_hole(a):
    return T.is_hole(a)

def atoms_of(t, acc):
    return T.atoms_of(t, acc)

def template_holes(Tm):
    core, tows = Tm
    acc = atoms_of(core, set())
    for h, e in tows.items():
        Cp, b = norm(e)
        acc.add(h); atoms_of(Cp, acc); atoms_of(b, acc)
    return {a for a in acc if is_hole(a)}

def next_index(Tm):
    hs = template_holes(Tm)
    return 1 + max((T.hole_index(h) for h in hs), default=-1)

# ---- matcher: every hole bound once per match; BOX bound once per LAYER ----
def _m(p, s, th, tab, tows):
    if not isinstance(p, tuple):
        if p in tows:
            if p in th:
                if th[p] == s:
                    yield th
                return
            Cp, b = norm(tows[p])
            for th1 in _mtow(Cp, b, s, th, tab, tows, 0):
                if p in th1:
                    if th1[p] == s:
                        yield th1
                else:
                    th2 = dict(th1); th2[p] = s
                    yield th2
            return
        if is_hole(p) or p == BOX:
            if p in th:
                if th[p] == s:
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

def _mlayer(Cp, s, th, tab, tows):
    """match one layer C against s: yields (theta without BOX, the subterm bound to BOX)"""
    outer = th.get(BOX, _MISSING)
    th0 = dict(th); th0.pop(BOX, None)
    for th1 in _m(Cp, s, th0, tab, tows):
        if BOX in th1:
            inner = th1[BOX]
            th2 = dict(th1); del th2[BOX]
            if outer is not _MISSING:
                th2[BOX] = outer
            yield th2, inner

def _mtow(Cp, b, s, th, tab, tows, n):
    if isinstance(s, tuple):
        for th1, inner in _mlayer(Cp, s, th, tab, tows):
            yield from _mtow(Cp, b, inner, th1, tab, tows, n + 1)
    elif s in tab:
        Cs, bs = norm(tab[s])
        outer = th.get(BOX, _MISSING)
        th0 = dict(th); th0.pop(BOX, None)
        for th1 in _m(Cp, Cs, th0, tab, tows):          # the source context, BOX against BOX
            if th1.get(BOX, BOX) != BOX:
                continue
            th1 = dict(th1); th1.pop(BOX, None)
            if outer is not _MISSING:
                th1[BOX] = outer
            yield from _m(b, bs, th1, tab, tows)
    if n >= 2:
        yield from _m(b, s, th, tab, tows)

def match_template(Tm, state, theta=None):
    core, tows = Tm
    t, tab = state
    ch, cargs = C.sym_spine(core)
    h, a = C.sym_spine(t)
    if ch != 'S' or h != 'S' or len(a) < len(cargs):
        return None
    def go(i, th):
        if i == len(cargs):
            yield th
            return
        for th1 in _m(cargs[i], a[i], th, tab, tows):
            yield from go(i + 1, th1)
    for th in go(0, dict(theta or {})):
        if all(k in th for k in tows):
            return th, a[len(cargs):]
    return None

# ---- checker ----
def _split(t, tab, nxt, h):
    Cp, b = norm(tab[h])
    out = []
    for r, fresh in ((plug(Cp, plug(Cp, b)), None), (plug(Cp, 't%d' % nxt), 't%d' % nxt)):
        tab2 = {}
        for k, e in tab.items():
            if k == h:
                continue
            Ck, bk = norm(e)
            tab2[k] = ('ctx', T.subst_atom(Ck, h, r), T.subst_atom(bk, h, r))
        if fresh:
            tab2[fresh] = ('ctx', Cp, b)
        out.append((T.subst_atom(t, h, r), tab2, nxt + 1 if fresh else nxt))
    return out

def _match_any(Ts, allowed, t, tab):
    for j in allowed:
        if match_template(Ts[j], (t, tab)) is not None:
            return j
    return None

def closure(Ts, i, N, allowed=None):
    allowed = range(len(Ts)) if allowed is None else allowed
    core, tows = Ts[i]
    if C.sym_spine(core)[0] != 'S':
        return False, 'malformed'
    work = [(core, {k: ('ctx',) + norm(e) for k, e in tows.items()}, next_index(Ts[i]), 0)]
    maxn, targets, branches = 0, set(), 1
    while work:
        t, tab, nxt, n = work.pop()
        h, a = C.sym_spine(t)
        if h in tab:
            branches += 1
            if branches > MAX_BRANCH:
                return False, 'branches'
            for t2, tab2, nxt2 in _split(t, tab, nxt, h):
                if n >= 1:
                    j = _match_any(Ts, allowed, t2, tab2)
                    if j is not None:
                        maxn = max(maxn, n); targets.add(j)
                        continue
                work.append((t2, tab2, nxt2, n))
            continue
        if h != 'S':
            return False, 'var-head'
        if len(a) < 3:
            return False, 'underflow'
        t2 = C.sym_head_step(t)
        n += 1
        j = _match_any(Ts, allowed, t2, tab)
        if j is not None:
            maxn = max(maxn, n); targets.add(j)
            continue
        if n >= N:
            return False, 'fuel'
        work.append((t2, tab, nxt, n))
    return True, (maxn, targets, branches)

_CHECKED = {}
def check_templates(Ts, N):
    if not Ts or N < 1:
        return False
    key = repr((Ts, N))
    r = _CHECKED.get(key)
    if r is None:
        r = all(closure(Ts, i, N)[0] for i in range(len(Ts)))
        if len(_CHECKED) > 5000:
            _CHECKED.clear()
        _CHECKED[key] = r
    return r

# ---- extractor (D1 chains of a 1,200-step trace; window [600, 900], lookahead 300) ----
def candidate_sets(term, steps=1200, maxT=80):
    st = T.Store()
    m = L.Machine(st, st.from_sym(C.sym_parse(term)))
    lens = []
    for n in range(steps + 1):
        if m.head != m.S or len(m.stk) < 3:
            return None
        if n % 100 == 0 and m.live(200_000) > 200_000:
            return None
        lens.append(len(m.stk)); m.step()
    LO, HI, H = steps // 2, 3 * steps // 4, steps // 4
    st = T.Store()
    m = L.Machine(st, st.from_sym(C.sym_parse(term)))
    D = DU.Dup(st, False)
    cores = []
    for n in range(HI + 1):
        if n >= LO:
            c = lens[n] - (min(lens[n:n + H + 1]) - 3)
            cores.append(m.args(c))
        m.step()
    D.upto(len(st.node) - 1)
    # the best chain per node (first path in order with height >= 2), as in Dup.upto
    def best(v):
        for p in D.P:
            ch = D.ch.get((p, v))
            if ch is not None and ch[1] >= 2:
                return p, ch
        return None
    heights = collections.defaultdict(set)
    seen, stack = set(), [x for args in cores for x in args]
    while stack:
        v = stack.pop()
        if v in seen or not isinstance(st.node[v], tuple):
            continue
        seen.add(v)
        bc = best(v)
        if bc is not None:
            p, ch = bc
            heights[ch[0]].add(ch[1])
            w, _ = A2.Abs.walk(D, v, p)
            _, _, leaves = D.ctx(v, w, DU.EXP)
            stack.extend(leaves); stack.append(ch[2])
        else:
            stack.extend(st.node[v])
    out = []
    for mode, pred in (('d2', lambda hs: len(hs) >= 2), ('d3m5', lambda hs: len(hs) >= 3 and max(hs) >= 5),
                       ('all', lambda hs: True)):
        params = {sig for sig, hs in heights.items() if pred(hs)}
        memo = {}
        def to_pat(v):
            r = memo.get(v)
            if r is not None:
                return r
            nd = st.node[v]
            if not isinstance(nd, tuple):
                r = 'S' if nd == 'S' else 'x' + nd[1:]
            else:
                bc = best(v)
                if bc is not None and bc[1][0] in params:
                    p, ch = bc
                    w, _ = A2.Abs.walk(D, v, p)
                    def cpat(u, d):
                        if u == w:
                            return BOX
                        t = st.node[u]
                        if d == 0 or not isinstance(t, tuple):
                            return to_pat(u)
                        return ('app', cpat(t[0], d - 1), cpat(t[1], d - 1))
                    r = ('tow', cpat(v, DU.EXP), to_pat(ch[2]))
                else:
                    r = ('app', to_pat(nd[0]), to_pat(nd[1]))
            memo[v] = r
            return r
        win = []
        for args in cores:
            pt = A('S', *[to_pat(x) for x in args])
            if pt not in win:
                win.append(pt)
            if len(win) > maxT:
                break
        if len(win) <= maxT:
            out.append((mode, win))
    return out

def name_towers(p):
    shapes = [T.hole_index(a) for a in atoms_of(p, set()) if is_hole(a)]
    nxt, tows, size = [1 + max(shapes, default=-1)], {}, [0]
    def go(u):
        size[0] += 1
        if size[0] > 20000:
            raise T._TooBig()
        if not isinstance(u, tuple):
            return u
        if u[0] == 'app':
            return ('app', go(u[1]), go(u[2]))
        Cp, b = go(u[1]), go(u[2])
        h = 't%d' % nxt[0]; nxt[0] += 1
        tows[h] = ('ctx', Cp, b)
        return h
    return go(p), tows

def entry(Ts, t, limit=900):
    u = t
    for n in range(limit + 1):
        h, a = C.sym_spine(u)
        if h != 'S':
            return None
        for j, Tm in enumerate(Ts):
            m = len(C.sym_spine(Tm[0])[1])
            if len(a) >= m and match_template(Tm, (A(h, *a[:m]), {})) is not None:
                return n, j
        u = C.sym_head_step(u)
        if u is None:
            return None
    return None

def dt_witness(term_sym, N=80):
    """(witness, mode) or (None, reason)"""
    from a3_lib import show_sym
    cands = candidate_sets(show_sym(term_sym))
    if cands is None:
        return None, 'trace'
    for mode, win in cands:
        try:
            Ts = [name_towers(p) for p in win]
        except T._TooBig:
            continue
        if check_templates(Ts, N):
            e = entry(Ts, term_sym)
            if e is None:
                return None, 'no-entry'
            n0, j = e
            return {'Ts': Ts, 'N': N, 'n0': n0, 'i': j, 'm': len(C.sym_spine(Ts[j][0])[1]), 'mode': mode}, None
    return None, 'not-closed'
