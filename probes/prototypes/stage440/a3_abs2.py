# a3: at which abstraction does the redex phase set of a divergent sub-engine settle?
#   R1 : right towers f^k b, identical layers                      (= the survey's family_key / tower_regular)
#   R* : right towers whose layers are equal MODULO R* (towers of towers, all heights forgotten)
#   C1 : context towers C^k[b] for one-hole contexts C of hole depth <= 3 (e.g. S [] c, [] c, a [] c), identical
#        off-path siblings
#   C* : context towers with siblings equal modulo C* (contexts of towers of contexts ...)
# Phase = abstraction of the first 3 arguments; settled = no new phase in [3N/4, N] that is not in [N/2, 3N/4).
# usage: a3_abs2.py START COUNT [N]   (terms from a3_terms.txt) -> a3_abs2.jsonl
import sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a3_lib as L
OUT = os.path.join(HERE, 'a3_abs2.jsonl')
STORE_CAP = 400_000

def paths(d):
    out = []
    for n in range(1, d + 1):
        for i in range(2 ** n):
            out.append(''.join('LR'[(i >> j) & 1] for j in range(n)))
    return out

class Abs:
    def __init__(self, st, P, star):
        self.st, self.P, self.star = st, P, star
        self.tab = {}; self.key = []; self.ab = []
        self.ch = {p: {} for p in P}
        self.depth = []

    def mk(self, k, d):
        i = self.tab.get(k)
        if i is None:
            i = self.tab[k] = len(self.key); self.key.append(k); self.depth.append(d)
        return i

    def walk(self, v, p):
        nd = self.st.node; sib = []
        for c in p:
            t = nd[v]
            if not isinstance(t, tuple):
                return None, None
            f, x = t
            if c == 'L':
                sib.append(x); v = f
            else:
                sib.append(f); v = x
        return v, sib

    def upto(self, n):
        nd = self.st.node
        for v in range(len(self.ab), n + 1):
            t = nd[v]
            if not isinstance(t, tuple):
                self.ab.append(self.mk(('S',) if t == 'S' else ('V', t), 0)); continue
            best = None
            for p in self.P:
                w, sib = self.walk(v, p)
                if w is None:
                    continue
                sig = (p, tuple(self.ab[s] if self.star else s for s in sib))
                cw = self.ch[p].get(w)
                if cw is not None and cw[0] == sig:
                    c = (sig, cw[1] + 1, cw[2])
                else:
                    c = (sig, 1, w)
                self.ch[p][v] = c
                if best is None and c[1] >= 2:
                    best = c
            if best is not None:
                sig, k, b = best
                sabs = tuple(self.ab[s] for s in self.walk_sibs(v, sig[0])) if not self.star else sig[1]
                d = max([1 + self.depth[s] for s in sabs] + [self.depth[self.ab[b]]])
                self.ab.append(self.mk(('C', sig[0], sabs, self.ab[b]), d))
            else:
                f, x = t
                self.ab.append(self.mk(('A', self.ab[f], self.ab[x]), max(self.depth[self.ab[f]], self.depth[self.ab[x]])))

    def walk_sibs(self, v, p):
        return self.walk(v, p)[1]

MODES = {'R1': (['R'], False), 'Rs': (['R'], True), 'C1': (paths(3), False), 'Cs': (paths(3), True)}

def analyse(term, N=3000):
    st = L.T.Store()
    m = L.Machine(st, st.from_sym(L.C.sym_parse(term)))
    abs_ = {k: Abs(st, P, s) for k, (P, s) in MODES.items()}
    q = {k: (set(), set()) for k in MODES}
    why = None; lens = []
    for n in range(N + 1):
        if m.head != m.S or len(m.stk) < 3:
            why = 'hnf@%d' % n; break
        if n % 100 == 0 and (len(st.node) > STORE_CAP or m.live(200_000) > 200_000):
            why = 'large@%d' % n; break
        lens.append(len(m.stk))
        if n >= N // 2:
            a = m.args(3)
            for k, ab in abs_.items():
                ab.upto(len(st.node) - 1)
                q[k][0 if n < 3 * N // 4 else 1].add(tuple(ab.ab[x] for x in a))
        m.step()
    res = {'t': term, 'why': why, 'store': len(st.node),
           'len': [lens[i] for i in (0, len(lens) // 2, len(lens) - 1)] if lens else []}
    for k in MODES:
        a, b = q[k]
        res[k] = [why is None and b <= a, len(a), len(b - a)]
    dd = abs_['Cs']
    res['Cs_depth'] = max((dd.depth[x] for x in dd.ab), default=0)
    return res

def main():
    start, cnt = int(sys.argv[1]), int(sys.argv[2])
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    terms = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'a3_terms.txt'))]
    with open(OUT, 'a') as f:
        for k in range(start, min(start + cnt, len(terms))):
            t0 = time.time()
            r = analyse(terms[k][1], N)
            r.update(k=k, cls=terms[k][0], sec=round(time.time() - t0, 2),
                     rss=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
            f.write(json.dumps(r) + '\n'); f.flush()

if __name__ == '__main__':
    main()
