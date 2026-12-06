import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
sys.setrecursionlimit(100000)
from stage447_sep import parse as _parse, show as _show
S = 0
# hash-consed terms: ints; 0 = S; table app
_tab = {}; _fun = [None]; _arg = [None]; _sz = [1]
def app(f, a):
    k = (f, a)
    r = _tab.get(k)
    if r is None:
        r = len(_fun); _tab[k] = r; _fun.append(f); _arg.append(a); _sz.append(min(_sz[f] + _sz[a], 10**18))
    return r
def fun(t): return _fun[t]
def arg(t): return _arg[t]
def size(t): return _sz[t]
def spine(t):
    a = []
    while t != 0: a.append(_arg[t]); t = _fun[t]
    return a[::-1]
def unspine(xs, h=0):
    for x in xs: h = app(h, x)
    return h
def head_step(t):
    a = spine(t)
    if len(a) < 3: return None
    x, y, z = a[0], a[1], a[2]
    return unspine(a[3:], app(app(x, z), app(y, z)))
def from_tuple(t):
    # stage447 parse returns? convert generically
    if t == 'S' or t == 0 or t is None: return 0
    return app(from_tuple(t[0]), from_tuple(t[1]))
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]
    def atom():
        tk = toks[pos[0]]; pos[0] += 1
        if tk == 'S': return 0
        assert tk == '('
        r = seq(); assert toks[pos[0]] == ')'; pos[0] += 1; return r
    def seq():
        r = atom()
        while pos[0] < len(toks) and toks[pos[0]] != ')': r = app(r, atom())
        return r
    return seq()
def show(t, top=True):
    if t == 0: return 'S'
    xs = spine(t)
    s = 'S ' + ' '.join(('S' if x == 0 else '(' + show(x) + ')') for x in xs)
    return s
def to_tuple(t):
    return 0 if t == 0 else (to_tuple(_fun[t]), to_tuple(_arg[t]))
def contract(t):
    # t = S x y z redex at root of t
    z = _arg[t]; y = _arg[_fun[t]]; x = _arg[_fun[_fun[t]]]
    return app(app(x, z), app(y, z))
def is_redex(t):
    return t != 0 and _fun[t] != 0 and _fun[_fun[t]] != 0 and _fun[_fun[_fun[t]]] == 0
def reset_tables():
    _tab.clear(); del _fun[1:]; del _arg[1:]; del _sz[1:]
