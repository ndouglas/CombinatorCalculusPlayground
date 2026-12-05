# minimal S-term toolkit: terms are 'S', 'Y' or tuples (f, a); hash-consed via intern dict
import sys
sys.setrecursionlimit(100000)
_tab = {}
def A(f, a):
    k = (f, a)
    r = _tab.get(k)
    if r is None:
        _tab[k] = k; r = k
    return r
def reset():
    _tab.clear()
S = 'S'; Y = 'Y'
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0
    def seq():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ')':
            tk = toks[pos]; pos += 1
            if tk == '(':
                x = seq(); assert toks[pos] == ')'; pos += 1
            else:
                x = tk
            t = x if t is None else A(t, x)
        return t
    return seq()
def show(t):
    if isinstance(t, str): return t
    f, a = t
    sa = show(a)
    if not isinstance(a, str): sa = '(' + sa + ')'
    return show(f) + ' ' + sa
_sz = {}
def size(t):
    if isinstance(t, str): return 1
    r = _sz.get(id(t))
    if r is None:
        # iterative
        st = [t]
        while st:
            u = st[-1]
            if isinstance(u, str): st.pop(); continue
            if id(u) in _sz: st.pop(); continue
            f, a = u
            pend = [x for x in (f, a) if not isinstance(x, str) and id(x) not in _sz]
            if pend: st.extend(pend); continue
            _sz[id(u)] = (1 if isinstance(f, str) else _sz[id(f)]) + (1 if isinstance(a, str) else _sz[id(a)])
            st.pop()
        r = _sz[id(t)]
    return r
def spine(t):
    args = []
    while not isinstance(t, str):
        args.append(t[1]); t = t[0]
    args.reverse()
    return t, args
def mk(h, args):
    for a in args: h = A(h, a)
    return h
def head_step(t):
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        x, y, z = args[:3]
        return mk(A(A(x, z), A(y, z)), args[3:])
    return None
def is_redex(t):
    return (not isinstance(t, str)) and (not isinstance(t[0], str)) and (not isinstance(t[0][0], str)) and t[0][0][0] == 'S'
def contract(t):
    x = t[0][0][1]; y = t[0][1]; z = t[1]
    return A(A(x, z), A(y, z))
def reducts(t):
    """all one-step reducts (any position); returns list"""
    out = []
    if isinstance(t, str): return out
    if is_redex(t): out.append(contract(t))
    f, a = t
    for f2 in reducts(f): out.append(A(f2, a))
    for a2 in reducts(a): out.append(A(f, a2))
    return out
def subst(t, old, new, memo=None):
    if memo is None: memo = {}
    if t == old: return new
    if isinstance(t, str): return t
    k = id(t)
    if k in memo: return memo[k]
    r = A(subst(t[0], old, new, memo), subst(t[1], old, new, memo))
    memo[k] = r; return r
def ycount(t, memo=None):
    """(unapplied Y, applied Y) occurrences counting multiplicity"""
    if memo is None: memo = {}
    if t == 'Y': return (1, 0)
    if isinstance(t, str): return (0, 0)
    k = id(t)
    if k in memo: return memo[k]
    f, a = t
    if f == 'Y': uf, af = 0, 1
    else: uf, af = ycount(f, memo)
    ua, aa = ycount(a, memo)
    r = (uf + ua, af + aa); memo[k] = r; return r
TW1 = parse('S (S (S S) S) (S S S)')
TW2 = parse('S (S S (S S S)) (S (S S S) S)')
CY = parse('S S S (S (S (S Y))) (S (S S))')
T1 = subst(CY, 'Y', TW1); T2 = subst(CY, 'Y', TW2)
