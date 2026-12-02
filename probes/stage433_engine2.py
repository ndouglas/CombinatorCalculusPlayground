# Stage 433: the 2-leaf-layer sawtooth engine in the plan's indexing.
# c = S (S S) (S S), T'_0 x = x, T'_{n+1} x = S S (T'_n x), F(j, b, y) = T'_j c (T'_{b+1} c) y   (the fixed tower is T'_{b+1},
# so cycle index b starts at 0 and no subtraction appears), W(b, y, Z) = T'_b c y Z.
# Engine round:  F(j+1, b, y) -> (4 head steps) -> y F(j,b,y) W(b, y, F(j,b,y)), then y's own round
#                y Z W -> (ry head steps) -> Z l_0 l_1 ... l_{q-1}   (hold-out: ry = 6, q = 3; companion: ry = 13, q = 5).
# Reset: F(0, b, y) -> F(b+2, b+1, y) in one head step, emitting nothing.
# State (j, b) has engine F(j+1, b, y); next((j+1, b)) = (j, b), next((0, b)) = (b+1, b+1).
# List orders: H.spine and H.permanent_items are earliest-first; "apps order" (Lean `apps Z [a1, ..., an] = Z a1 ... an`)
# is the spine order of the Z-headed term, i.e. latest item first.  block() returns apps order.
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
from stage431_engine import head_steps, lean_literal

HOLD_T = 'S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)'
HOLD_Y = 'S (S (S (S S))) S'
COMP_T = 'S (S (S S) (S S)) (S S S) (S (S S) (S S))'
COMP_Y = 'S S S (S (S S) (S S))'
RY = {HOLD_Y: 6, COMP_Y: 13}

SS = H.app(H.S, H.S)
C2 = H.app(H.app(H.S, H.app(H.S, H.S)), SS)      # S (S S) (S S)

def tower2(n, x):
    """T'_n x: n nested 2-leaf layers S S (.) around x"""
    for _ in range(n):
        x = H.app(SS, x)
    return x

def F(j, b, y):
    return H.app(H.app(tower2(j, C2), tower2(b + 1, C2)), y)

def W(b, y, Z):
    return H.app(H.app(tower2(b, C2), y), Z)

def next(s):
    j, b = s
    return (j - 1, b) if j > 0 else (b + 1, b + 1)

def block(j, b, y, ry):
    """the l-list of F(j+1, b, y) -> apps F(j, b, y) l, apps order (latest item first)"""
    sp = H.spine(head_steps(F(j + 1, b, y), 4 + ry))
    base = H.spine(F(j, b, y))
    if sp[:len(base)] != base:
        raise ValueError(f"spine prefix is not F({j},{b},y)")
    return sp[len(base):]

def predicted_stream(prefix, s0, n_items, y, ry):
    """earliest first: prefix, then the blocks of the states s0, next(s0), ... each reversed"""
    out = list(prefix)
    s = s0
    while len(out) < n_items:
        out.extend(block(s[0], s[1], y, ry)[::-1])
        s = next(s)
    return out[:n_items]

HOLD_PREFIX = [H.spine(head_steps(parse(HOLD_T), 6))[-1]]
COMP_PREFIX = []

# ---- symbolic reducer over nested tuples ('app', f, x) with atoms 'S', 'Z', 'W' ----
def sym_app(*ts):
    t = ts[0]
    for u in ts[1:]:
        t = ('app', t, u)
    return t

def sym_spine(t):
    args = []
    while isinstance(t, tuple):
        args.append(t[2]); t = t[1]
    return t, args[::-1]

def sym_parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0
    def expr():
        nonlocal pos
        items = []
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == '(':
                pos += 1; items.append(expr()); pos += 1
            else:
                items.append(toks[pos]); pos += 1
        return sym_app(*items)
    return expr()

def sym_head_step(t):
    h, a = sym_spine(t)
    if h == 'S' and len(a) >= 3:
        x, y, z = a[:3]
        return sym_app(x, z, sym_app(y, z), *a[3:])
    return None

def sym_round(y_str):
    """head-reduce y Z W (Z, W atoms) until the head is Z: (steps, items in apps order)"""
    t = sym_app(sym_parse(y_str), 'Z', 'W')
    steps = 0
    while sym_spine(t)[0] != 'Z':
        t = sym_head_step(t)
        if t is None:
            raise ValueError("head normal form not headed by Z")
        steps += 1
    return steps, sym_spine(t)[1]

def sym_lean(t):
    if not isinstance(t, tuple):
        return t
    def arg(u):
        return u if not isinstance(u, tuple) else "(" + sym_lean(u) + ")"
    return "app " + arg(t[1]) + " " + arg(t[2])

def instantiate(sym, Z, W_):
    if isinstance(sym, tuple):
        return H.app(instantiate(sym[1], Z, W_), instantiate(sym[2], Z, W_))
    return {'S': H.S, 'Z': Z, 'W': W_}[sym]

def kinds_table(y, ry, j, b):
    """for each slot of block(j, b, y, ry) (apps order): the kinds of its first six children"""
    return [[H.node(c)[0] for c in H.node(slot)[1][:6]] for slot in block(j, b, y, ry)]

if __name__ == '__main__':
    print("holdY =", lean_literal(parse(HOLD_Y)))
    print("compY =", lean_literal(parse(COMP_Y)))
    for name, ys in (("hold", HOLD_Y), ("comp", COMP_Y)):
        steps, items = sym_round(ys)
        print(f"{name} l (ry = {steps}, q = {len(items)}): fun Z W => [" + ", ".join(sym_lean(t) for t in items) + "]")
    print("holdT =", lean_literal(parse(HOLD_T)))
    print("compT =", lean_literal(parse(COMP_T)))
    print("hold prefix item =", lean_literal(HOLD_PREFIX[0]))
    for name, ys in (("hold", HOLD_Y), ("comp", COMP_Y)):
        print(f"kinds {name}, (j, b) = (3, 2), slots in apps order:")
        for i, row in enumerate(kinds_table(parse(ys), RY[ys], 3, 2)):
            print(f"  slot {i}: {row}")
    print("reading sanity (lazy_compare, budget 300000):")
    for name, ys in (("hold", HOLD_Y), ("comp", COMP_Y)):
        y = parse(ys)
        for b in range(0, 4):
            print(f"  {name} W-reading b={b} vs b+1:",
                  H.lazy_compare(W(b, y, F(1, b, y)), W(b + 1, y, F(1, b + 1, y)), 300000))
        for b in (1, 2):
            print(f"  {name} same-cycle engines b={b}: F(2,{b}) vs F(1,{b}):",
                  H.lazy_compare(F(2, b, y), F(1, b, y), 300000))
