# scratch: does the glider p p p (p = S (C (S S))) carry a numeral passenger intact across generations?
import sys
sys.setrecursionlimit(10000)
def ap(*xs):
    t = xs[0]
    for x in xs[1:]: t = (t, x)
    return t
def num(j):
    t = 'S'
    for _ in range(j): t = ap(ap('C','C'), t)
    return t
def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[1]); t = t[0]
    return t, args[::-1]
def numval(t):
    j = 0
    while t != 'S':
        if not (isinstance(t, tuple) and t[0] == ('C','C')): return None
        t = t[1]; j += 1
    return j
def show(t):
    j = numval(t)
    if j is not None: return f"N{j}"
    if not isinstance(t, tuple): return t
    h, args = spine(t)
    return ' '.join([show(h)] + [('(' + show(a) + ')') if isinstance(a, tuple) and numval(a) is None else show(a) for a in args])
def lo_step(t):
    """one leftmost-outermost step, or None"""
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        f, g, x = args[:3]; return ap(ap(f, x, ap(g, x)), *args[3:])
    if h == 'C' and len(args) >= 3:
        x, y, z = args[:3]; return ap(ap(x, z, y), *args[3:])
    for i, a in enumerate(args):
        r = lo_step(a)
        if r is not None:
            na = list(args); na[i] = r; return ap(h, *na)
    return None
p = ap('S', ap('C', ap('S','S')))
def run(t, n, every=1):
    for i in range(n):
        if i % every == 0: print(f"{i:4d}: {show(t)}")
        t2 = lo_step(t)
        if t2 is None: print("NF at", i); return
        t = t2
for m in (3,):
    print("== glider with passenger N_m and a rider x:  p p p N_m x")
    run(ap(p, p, p, num(m), 'C'), 40)
