# a3: DUPLICATING towers.  A chain v_0, v_1, ... with v_j = C[v_{j+1}] for ONE context C in which the hole may occur
# SEVERAL times (shared DAG node), e.g. C[v] = (c2 v) (c1 (c2 v)).  Plain towers are the special case C = f [].
#   D1 : contexts compared with identical fixed parts (node ids)       Ds : fixed parts compared modulo Ds
# The context of v w.r.t. w = walk(v, p) (p a path of length <= 3) is v expanded to depth <= EXP with every occurrence
# of w replaced by the hole and every other frontier node kept as a leaf.  Phase = abstraction of the first 3
# arguments; settled = no new phase in [3N/4, N].
# usage: a3_dup.py START COUNT [N] -> a3_dup.jsonl
import sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a3_lib as L
import a3_abs2 as A2
EXP = int(os.environ.get('A3_EXP', 4))

class Dup:
    def __init__(self, st, star):
        self.st, self.star = st, star
        self.tab = {}; self.key = []; self.ab = []; self.ch = {}; self.nest = []
        self.P = A2.paths(int(os.environ.get('A3_PLEN', 3))) + ['R' * n for n in range(4, 1 + int(os.environ.get('A3_RLEN', 0)))]

    def mk(self, k, d):
        i = self.tab.get(k)
        if i is None:
            i = self.tab[k] = len(self.key); self.key.append(k); self.nest.append(d)
        return i

    def ctx(self, v, w, e):
        """(context, dup count, leaves) of v w.r.t. w, or None when w does not occur within depth EXP"""
        nd = self.st.node
        cnt = [0]; leaves = []
        def go(u, d):
            if u == w:
                cnt[0] += 1; return '[]'
            t = nd[u]
            if d == 0 or not isinstance(t, tuple):
                leaves.append(u)
                return ('L', self.ab[u] if self.star else u)
            return (go(t[0], d - 1), go(t[1], d - 1))
        c = go(v, e)
        return (c, cnt[0], leaves) if cnt[0] else None

    def upto(self, n):
        nd = self.st.node
        for v in range(len(self.ab), n + 1):
            t = nd[v]
            if not isinstance(t, tuple):
                self.ab.append(self.mk(('S',) if t == 'S' else ('V', t), 0)); continue
            best = None
            for p in self.P:
                w, _ = A2.Abs.walk(self, v, p)
                if w is None:
                    continue
                c = self.ctx(v, w, EXP)
                if c is None:
                    continue
                sig = (p, hash(c[0]) if os.environ.get('A3_HASH') else c[0])
                cw = self.ch.get((p, w))
                ch = (sig, cw[1] + 1, cw[2], c[1]) if cw is not None and cw[0] == sig else (sig, 1, w, c[1])
                self.ch[(p, v)] = ch
                if best is None and ch[1] >= 2:
                    best = (ch, c[2])
            if best is not None:
                (sig, k, b, dup), leaves = best
                fixed = tuple(self.ab[u] for u in leaves) if not self.star else ()
                d = max([1 + self.nest[self.ab[u]] for u in leaves] + [self.nest[self.ab[b]]])
                self.ab.append(self.mk(('D', sig, fixed, self.ab[b]), d))
            else:
                f, x = t
                self.ab.append(self.mk(('A', self.ab[f], self.ab[x]), max(self.nest[self.ab[f]], self.nest[self.ab[x]])))

def analyse(term, N=3000):
    st = L.T.Store()
    m = L.Machine(st, st.from_sym(L.C.sym_parse(term)))
    ab = {'D1': Dup(st, False), 'Ds': Dup(st, True)}
    q = {k: (set(), set()) for k in ab}
    dupmax = 0
    for n in range(N + 1):
        if m.head != m.S or len(m.stk) < 3:
            return {'t': term, 'why': 'hnf@%d' % n}
        if n % 100 == 0 and m.live(200_000) > 200_000:
            return {'t': term, 'why': 'large@%d' % n}
        if n >= N // 2:
            a = m.args(3)
            for k, A in ab.items():
                A.upto(len(st.node) - 1)
                q[k][0 if n < 3 * N // 4 else 1].add(tuple(A.ab[x] for x in a))
        m.step()
    res = {'t': term, 'why': None}
    for k in ab:
        a, b = q[k]
        res[k] = [b <= a, len(a), len(b - a)]
    A = ab['D1']
    res['dupctx'] = sum(1 for (p, v), ch in A.ch.items() if ch[1] >= 2 and ch[3] >= 2)
    return res

def main():
    a, b = int(sys.argv[1]), int(sys.argv[2])
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    terms = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'a3_terms.txt'))]
    with open(os.path.join(HERE, os.environ.get('A3_OUT', 'a3_dup.jsonl')), 'a') as f:
        for k in range(a, min(a + b, len(terms))):
            t0 = time.time()
            r = analyse(terms[k][1], N); r.update(k=k, cls=terms[k][0], sec=round(time.time() - t0, 2))
            r['rss'] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20)
            f.write(json.dumps(r) + '\n'); f.flush()

if __name__ == '__main__':
    main()
