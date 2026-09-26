# Stage 399b (C26, the Conway route): shared simulator for the stage399_c26_* probes.
# Terms: atoms 'S','C' or any other string = opaque variable (never fires); ('app',f,x).
# Rules (SCStep.S_red / C_red): S f g x -> f x (g x);  C f g x -> f x g.
# Schedule: leftmost-outermost (head redex first; else leftmost-innermost-first-arg order),
# identical to probes/stage386_design_checks.py `lm`, but iterative on the spine.
import sys
sys.setrecursionlimit(100000)

def app(a, b): return ('app', a, b)
def build(h, args):
    for a in args: h = app(h, a)
    return h
def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[2]); t = t[1]
    return t, args[::-1]

def lm(t):
    """one leftmost-outermost step, or None if normal"""
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        f, g, x = args[:3]; return build(app(app(f, x), app(g, x)), args[3:])
    if h == 'C' and len(args) >= 3:
        x, y, z = args[:3]; return build(app(app(x, z), y), args[3:])
    for i, a in enumerate(args):
        u = lm(a)
        if u is not None:
            return build(h, args[:i] + [u] + args[i+1:])
    return None

def head_step(t):
    """one step only if the head is a redex (the forced march); else None"""
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        f, g, x = args[:3]; return build(app(app(f, x), app(g, x)), args[3:])
    if h == 'C' and len(args) >= 3:
        x, y, z = args[:3]; return build(app(app(x, z), y), args[3:])
    return None

def size(t): return 1 if not isinstance(t, tuple) else size(t[1]) + size(t[2])

def render(t):
    if not isinstance(t, tuple): return t
    l = render(t[1]); r = render(t[2])
    return f"{l} ({r})" if isinstance(t[2], tuple) else f"{l} {r}"

def run(t, n=60, step=head_step):
    out = [t]
    for _ in range(n):
        u = step(t)
        if u is None: break
        t = u; out.append(t)
    return out

def normalize(t, fuel=20000, maxsize=20000):
    """('nf', t) | ('fuel', t) | ('big', t)"""
    for _ in range(fuel):
        u = lm(t)
        if u is None: return ('nf', t)
        t = u
        if size(t) > maxsize: return ('big', t)
    return ('fuel', t)

def has(t, v):
    if not isinstance(t, tuple): return t == v
    return has(t[1], v) or has(t[2], v)

# ---- the Stage 389 P/K layer
def cell(a, rest): return app(app('C', app('C', a)), rest)       # scCell2
def P(g): return app(app('C', 'S'), g)                             # scPush
K = app('C', app('C', 'S'))                                        # scKill
def word(instrs, core):
    w = core
    for a in reversed(instrs): w = cell(a, w)
    return w
def pay(a): return app('C', app('C', a))    # payload g with g B = cell(a, B): pushes a readable cell
def decode(t, core_pred):
    """read a two-level word top-first into instruction list; returns (instrs, core)"""
    out = []
    while True:
        h, args = spine(t)
        if h == 'C' and len(args) == 2:
            a1 = args[0]; h2, a2 = spine(a1)
            if h2 == 'C' and len(a2) == 1 and not core_pred(t):
                out.append(a2[0]); t = args[1]; continue
        return out, t
def name(a):
    if a == K: return 'K'
    h, args = spine(a)
    if h == 'C' and len(args) == 2 and args[0] == 'S': return 'P[' + render(args[1]) + ']'
    return render(a)
