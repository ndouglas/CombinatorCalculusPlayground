# a3: height relations among the tower occurrences of the window states (window [600, 900] of a 1,200-step trace,
# core prefix as the extractor).  Towers: R (plain, identical layers) or D (context / duplicating, a3_dup D1).
# Per skeleton (pattern with heights forgotten): the varying tower positions, and their classes under
#   'offset'  h_i - h_j constant over the skeleton's states;  'affine' h_i = a h_j + c (a in 2..4) over >= 3 states.
# Output per term: #skeletons, positions, varying, offset classes (max over skeletons), free params after affine.
# usage: a3_links.py MODE START COUNT  (MODE R or D; terms from a3_terms.txt, or 'rej' for tmpl rejects list)
import sys, os, json, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a3_lib as L
import a3_dup as DU
import a3_abs2 as A2
T, C = L.T, L.C

def window(term, steps=int(os.environ.get('A3_STEPS', 1200))):
    st = T.Store(); m = L.Machine(st, st.from_sym(C.sym_parse(term))); lens = []
    for n in range(steps + 1):
        if m.head != m.S or len(m.stk) < 3 or (n % 100 == 0 and m.live(200_000) > 200_000):
            return None
        lens.append(len(m.stk)); m.step()
    LO, HI, H = steps // 2, 3 * steps // 4, steps // 4
    st = T.Store(); m = L.Machine(st, st.from_sym(C.sym_parse(term))); cores = []
    for n in range(HI + 1):
        if n >= LO:
            cores.append(m.args(lens[n] - (min(lens[n:n + H + 1]) - 3)))
        m.step()
    return st, cores

def patterns(st, cores, mode):
    if mode == 'R':
        Ab = A2.Abs(st, ['R'], False); P = ['R']; ch = lambda p, v: Ab.ch['R'].get(v)
        Ab.upto(len(st.node) - 1)
        walk = lambda v, p: A2.Abs.walk(Ab, v, p)
        ctxleaves = lambda v, w: [st.node[v][0]]
    else:
        Ab = DU.Dup(st, False); P = Ab.P; ch = lambda p, v: Ab.ch.get((p, v))
        Ab.upto(len(st.node) - 1)
        walk = lambda v, p: A2.Abs.walk(Ab, v, p)
        ctxleaves = lambda v, w: Ab.ctx(v, w, DU.EXP)[2]
    memo = {}
    def go(v):
        r = memo.get(v)
        if r is not None:
            return r
        nd = st.node[v]
        if not isinstance(nd, tuple):
            r = (nd, ())
        else:
            best = None
            for p in P:
                c = ch(p, v)
                if c is not None and c[1] >= 2:
                    best = (p, c); break
            if best:
                p, c = best
                w, _ = walk(v, p)
                parts = [go(u) for u in ctxleaves(v, w)]
                bp = go(c[2])
                r = (('T', c[0], tuple(x[0] for x in parts), bp[0]), (c[1],) + sum((x[1] for x in parts), ()) + bp[1])
            else:
                a, b = go(nd[0]), go(nd[1])
                r = (('A', a[0], b[0]), a[1] + b[1])
        memo[v] = r
        return r
    out = collections.defaultdict(list)
    for args in cores:
        ps = [go(x) for x in args]
        sk = tuple(p[0] for p in ps); hs = sum((p[1] for p in ps), ())
        out[repr(sk)].append(hs)
    return out

def relations(hss):
    n = len(hss[0]); rows = [list(h) for h in set(hss)]
    vary = [i for i in range(n) if len(set(r[i] for r in rows)) > 1]
    cls = []
    for i in vary:
        for c in cls:
            j = c[0]
            if len(set(r[i] - r[j] for r in rows)) == 1:
                c.append(i); break
        else:
            cls.append([i])
    # affine merge between class representatives
    free = list(cls)
    merged = True
    while merged:
        merged = False
        for x in range(len(free)):
            for y in range(len(free)):
                if x == y:
                    continue
                i, j = free[x][0], free[y][0]
                for a in (2, 3, 4):
                    if len(rows) >= 3 and len(set(r[i] - a * r[j] for r in rows)) == 1:
                        free[y] = free[y] + free[x]; del free[x]; merged = True; break
                if merged:
                    break
            if merged:
                break
    return n, len(vary), len(cls), len(free), len(rows)

def analyse(term, mode):
    w = window(term)
    if w is None:
        return {'t': term, 'why': 'trace'}
    st, cores = w
    out = patterns(st, cores, mode)
    rel = [relations(v) for v in out.values()]
    return {'t': term, 'why': None, 'sk': len(out), 'pos': max(r[0] for r in rel), 'vary': max(r[1] for r in rel),
            'offcls': max(r[2] for r in rel), 'free': max(r[3] for r in rel),
            'states_per_sk': sorted(r[4] for r in rel)[len(rel) // 2]}

def main():
    mode, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    src = sys.argv[4] if len(sys.argv) > 4 else 'a3_terms.txt'
    terms = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, src))]
    with open(os.path.join(HERE, 'a3_links_%s.jsonl' % mode), 'a') as f:
        for k in range(a, min(a + b, len(terms))):
            r = analyse(terms[k][-1], mode); r.update(k=k, cls=terms[k][0])
            f.write(json.dumps(r) + '\n'); f.flush()

if __name__ == '__main__':
    main()
