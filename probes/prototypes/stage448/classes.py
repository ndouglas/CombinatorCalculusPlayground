# n16 (1): joinability partition of all S-terms with <= N leaves (under-approximation of convertibility classes).
# Each term gets a bounded reduct set (BFS over all redexes, reducts of size <= SMAX, <= M per term); terms sharing a
# reduct are joinable (hence convertible); union-find. Terms are interned ints (0 = S).
import sys, json, time
from lock import gen

class T:
    def __init__(self):
        self.tab = {}; self.kids = [None]; self.sz = [1]
    def mk(self, f, a):
        k = (f, a); r = self.tab.get(k)
        if r is None:
            r = len(self.kids); self.tab[k] = r; self.kids.append(k); self.sz.append(self.sz[f] + self.sz[a])
        return r
    def intern(self, t):
        return 0 if t == 'S' else self.mk(self.intern(t[0]), self.intern(t[1]))
    def isredex(self, n):
        if n == 0: return False
        f = self.kids[n][0]
        if f == 0: return False
        g = self.kids[f][0]
        if g == 0: return False
        return self.kids[g][0] == 0
    def contract(self, n):
        f, z = self.kids[n]; g, y = self.kids[f]; x = self.kids[g][1]
        return self.mk(self.mk(x, z), self.mk(y, z))
    def reducts(self, n, smax):
        out = []
        if n == 0 or self.sz[n] > smax + 0: pass
        if n == 0: return out
        if self.isredex(n):
            c = self.contract(n)
            out.append(c)
        f, a = self.kids[n]
        for f2 in self.reducts(f, smax): out.append(self.mk(f2, a))
        for a2 in self.reducts(a, smax): out.append(self.mk(f, a2))
        return out
    def isnf(self, n):
        if n == 0: return True
        return not self.isredex(n) and self.isnf(self.kids[n][0]) and self.isnf(self.kids[n][1])
    def show(self, n):
        if n == 0: return 'S'
        f, a = self.kids[n]; sa = self.show(a)
        return self.show(f) + ' ' + (sa if a == 0 else '(' + sa + ')')

def bfs(T_, n, smax, M):
    seen = {n}; fr = [n]; full = True
    while fr:
        nxt = []
        for v in fr:
            for w in T_.reducts(v, smax):
                if T_.sz[w] > smax: full = False; continue
                if w not in seen:
                    seen.add(w); nxt.append(w)
                    if len(seen) >= M: return seen, False
        fr = nxt
    return seen, full

def main():
    N, SMAX, M = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    T_ = T(); terms = []
    for nl in range(1, N + 1):
        for t in gen(nl): terms.append(T_.intern(t))
    par = list(range(len(terms)))
    def find(i):
        while par[i] != i:
            par[i] = par[par[i]]; i = par[i]
        return i
    owner = {}; complete = []; hasnf = []
    t0 = time.time()
    for i, n in enumerate(terms):
        rs, full = bfs(T_, n, SMAX, M)
        complete.append(full)
        hasnf.append(any(T_.isnf(r) for r in rs))
        for r in rs:
            j = owner.get(r)
            if j is None: owner[r] = i
            else:
                a, b = find(i), find(j)
                if a != b: par[a] = b
        if i % 2000 == 0: print('#', i, len(T_.kids), round(time.time() - t0), file=sys.stderr, flush=True)
    cls = {}
    for i in range(len(terms)): cls.setdefault(find(i), []).append(i)
    out = []
    for root, mem in cls.items():
        out.append({'members': [T_.show(terms[i]) for i in mem], 'sizes': [T_.sz[terms[i]] for i in mem],
                    'complete': [complete[i] for i in mem], 'wn': any(hasnf[i] for i in mem)})
    json.dump(out, open('classes_N%d.json' % N, 'w'))
    print('# classes', len(out), 'terms', len(terms), 'nodes', len(T_.kids), file=sys.stderr)

main()
