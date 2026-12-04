# analysis v2: grown predecessors (variable period), skeleton classes, growth contexts as towers F^r
from j10_lib import NATOMS
from j10_tmpl import LGG, same_skeleton, contains


def path_to(st, big, small, cap=4000):
    """the node list on ONE tree path from big down to small (DFS, first found), or None"""
    if st.SZ[big] > cap * 50: return None
    stack = [(big, [big])]; seen = set()
    while stack:
        u, p = stack.pop()
        if u == small: return p
        if u < NATOMS or u in seen: continue
        seen.add(u)
        stack.append((st.R[u], p + [st.R[u]])); stack.append((st.L[u], p + [st.L[u]]))
    return None


def ctx_str(st, big, small, cap=400):
    out = []
    def go(u, paren):
        if len(out) > cap: return
        if u == small: out.append('#'); return
        if u < NATOMS: out.append(['S', 'v0', 'Y', 'v1'][u]); return
        if paren: out.append('(')
        go(st.L[u], False); out.append(' '); go(st.R[u], True)
        if paren: out.append(')')
    go(big, False)
    s = ''.join(out)
    return s if len(s) <= cap else None


def tower(st, big, small, same_ctx):
    """b = F^r[a] along one path: smallest period q (in path steps) with equal contexts; -> (r, F string) or None"""
    p = path_to(st, big, small)
    if p is None: return None
    d = len(p) - 1
    for q in range(1, d + 1):
        if d % q: continue
        if all(same_ctx(st, p[i], p[i + q], p[i + q], p[i + 2 * q]) for i in range(0, d - q, q)):
            return d // q, ctx_str(st, p[0], p[q], 120)
    return None


def analyse2(st, U, same_ctx, late_from=None, hmax=3):
    n = len(U)
    lf = n // 2 if late_from is None else late_from
    per = []
    classes = []   # (lgg, root) representatives
    towers = {}
    for l in range(max(lf, 1), n):
        best = None
        for k in range(l - 1, -1, -1):
            g = LGG(st, coarse=True); r = g.gen(U[k], U[l])
            h = len(g.holes)
            if h == 0 or h > hmax: continue
            if not all(a != b and contains(st, b, a) for (a, b) in g.holes): continue
            if best is None or h < best[1]: best = (k, h, g, r)
            if h == 1: break
        if best is None: per.append(None); continue
        k, h, g, r = best
        cls = None
        for i, (g2, r2) in enumerate(classes):
            if same_skeleton(g, r, g2, r2): cls = i; break
        if cls is None: classes.append((g, r)); cls = len(classes) - 1
        tw = []
        for (a, b) in g.holes:
            t = tower(st, b, a, same_ctx)
            tw.append(t)
            if t and t[0] >= 2: towers[t[1]] = towers.get(t[1], 0) + 1
        per.append(dict(l=l + 1, k=k + 1, h=h, cls=cls, tw=[(t[0] if t else None) for t in tw]))
    ok = [x for x in per if x]
    return dict(late=len(per), grown=len(ok), classes=len(classes), towerF=towers,
                rmax=max([t for x in ok for t in x['tw'] if t] or [0]), towers2=sum(1 for x in ok if any(t and t >= 2 for t in x['tw'])), per=per)
