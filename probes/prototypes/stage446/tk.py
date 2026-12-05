# w13 toolkit: marked terms over S, Y ('Y' = twin hole); tuples hash-consed
import sys
sys.setrecursionlimit(200000)
_tab = {}
def A(f, a):
    k = (f, a); r = _tab.get(k)
    if r is None: _tab[k] = k; r = k
    return r
def reset(): _tab.clear(); _sz.clear(); _ua.clear()
S = 'S'; Y = 'Y'
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = 0
    def seq():
        nonlocal pos; t = None
        while pos < len(toks) and toks[pos] != ')':
            tk = toks[pos]; pos += 1
            if tk == '(':
                x = seq(); pos += 1
            else: x = tk
            t = x if t is None else A(t, x)
        return t
    return seq()
_sz = {}
def size(t):
    if isinstance(t, str): return 1
    r = _sz.get(t)
    if r is None:
        st = [t]
        while st:
            u = st[-1]
            if isinstance(u, str) or u in _sz: st.pop(); continue
            pend = [x for x in u if not isinstance(x, str) and x not in _sz]
            if pend: st.extend(pend); continue
            _sz[u] = size(u[0]) + size(u[1]); st.pop()
        r = _sz[t]
    return r
_ua = {}
def unapplied(t):
    """number of unapplied Y occurrences (multiplicity)"""
    if t == 'Y': return 1
    if isinstance(t, str): return 0
    r = _ua.get(t)
    if r is None:
        st = [t]
        while st:
            u = st[-1]
            if isinstance(u, str) or u in _ua: st.pop(); continue
            pend = [x for x in u if not isinstance(x, str) and x not in _ua]
            if pend: st.extend(pend); continue
            f, a = u
            uf = 0 if f == 'Y' else (unapplied(f))
            _ua[u] = uf + unapplied(a); st.pop()
        r = _ua[t]
    return r
def spine(t):
    args = []
    while not isinstance(t, str): args.append(t[1]); t = t[0]
    args.reverse(); return t, args
def mk(h, args):
    for a in args: h = A(h, a)
    return h
def twinW(a): return A(A(a, A(S, a)), A(A(S, a), A(S, a)))
def twinN(a):
    W = twinW(a)
    return A(A(a, W), A(A(a, W), A(A(S, a), W)))
def head_step(t):
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        x, y, z = args[:3]; return mk(A(A(x, z), A(y, z)), args[3:])
    if h == 'Y' and len(args) >= 1:
        return mk(twinN(args[0]), args[1:])
    return None
def subst(t, old, new, memo=None):
    if memo is None: memo = {}
    if t == old: return new
    if isinstance(t, str): return t
    r = memo.get(t)
    if r is None:
        r = A(subst(t[0], old, new, memo), subst(t[1], old, new, memo)); memo[t] = r
    return r
TW1s = 'S (S (S S) S) (S S S)'; TW2s = 'S (S S (S S S)) (S (S S S) S)'
CYs = 'S S S (S (S (S Y))) (S (S S))'
class Abbr:
    def __init__(self, K=200):
        self.T = parse('S (S S)'); self.B = parse('S (S (S Y))')
        self.Q = [parse('S (S (S (S Y))) (S (S S))')]
        for i in range(K): self.Q.append(A(self.T, self.Q[-1]))
        self.tab = {self.T: 'T', self.B: 'B', parse('S (S Y)'): 'SSY', parse('S Y'): 'SY'}
        for i, q in enumerate(self.Q): self.tab[q] = 'Q%d' % i
    def show(self, t, cap=300):
        out = []
        def go(t, paren):
            if sum(map(len, out)) > cap: return
            if t in self.tab: out.append(self.tab[t]); return
            if isinstance(t, str): out.append(t); return
            if paren: out.append('(')
            go(t[0], False); out.append(' '); go(t[1], True)
            if paren: out.append(')')
        go(t, False); s = ''.join(out)
        return s if len(s) <= cap else s[:cap] + '...'
