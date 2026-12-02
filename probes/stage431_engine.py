# Stage 431: the sawtooth engine as a two-parameter family. T0 = S S S (S (S S)) (S (S S)) S is head-divergent.
# Its permanent stream is a 26-step prefix (six items, ending at sawR(0)) followed by cycles b = 1, 2, 3, ...
# Cycle b starts at sawA(b, b): countdown rounds j = b-1..0 (3 head steps each, emitting sawItem(j, b)), the bottom
# round sawA(0, b) -> sawR(b) . sawItemR(b) (3 head steps), then the refill sawR(b) -> sawA(b+1, b+1) (1 head step).
# So cycle b has b+1 items; sawR(0) refills straight into cycle 1, so there is no cycle 0.
# Tower index convention: the fixed tower is tower(b+1, W), so b starts at 0 and no subtraction appears.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse

SS = H.app(H.S, H.S)
S_SS = H.app(H.S, SS)
W = H.app(H.app(H.S, S_SS), H.app(H.S, SS))      # S (S (S S)) (S (S S))
T0 = parse("S S S (S (S S)) (S (S S)) S")

def tower(n, x):
    """n nested 3-leaf layers S (S S) (.) around x: tower(0, x) = x"""
    for _ in range(n):
        x = H.app(S_SS, x)
    return x

def sawA(k, b):
    return H.app(H.app(H.app(H.app(H.S, SS), tower(k, W)), tower(b + 1, W)), H.S)

def sawR(b):
    return H.app(H.app(W, tower(b + 1, W)), H.S)

def sawItem(j, b):
    inner = H.app(H.app(H.app(H.S, SS), tower(j, W)), tower(b + 1, W))
    return H.app(H.app(H.app(H.app(H.S, SS), tower(b, W)), inner), H.S)

def sawItemR(b):
    return H.app(H.app(H.app(H.app(H.S, SS), tower(b, W)), H.app(W, tower(b + 1, W))), H.S)

def head_steps(t, n):
    for i in range(n):
        t = H.head_step(t)
        if t is None:
            raise ValueError(f"hnf after {i} steps")
    return t

PREFIX_ITEMS = H.spine(head_steps(T0, 26))[-6:][::-1]   # bottom first

def prefix_engines():
    """[(s_m, engine_m) for m = 0..5]: s_m is the first head step of T0 at which the bottom m spine arguments are
    PREFIX_ITEMS[:m] (bottom first); engine_m is that reduct with those m arguments removed (engine_0 = T0)."""
    out = []
    for m in range(6):
        for s in range(0, 28):
            sp = H.spine(head_steps(T0, s))
            if m == 0 or (len(sp) >= m and sp[-m:][::-1] == PREFIX_ITEMS[:m]):
                out.append((s, H.unspine(sp[:-m]) if m else head_steps(T0, s)))
                break
        else:
            raise ValueError(f"no step puts item {m} in place")
    return out

def predicted_stream(n_items):
    # the prefix ends at sawR(0), whose refill goes straight to sawA(1, 1): cycle 0 emits no items, so cycles start at b = 1
    out = list(PREFIX_ITEMS)
    b = 1
    while len(out) < n_items:
        out.extend(sawItem(j, b) for j in range(b - 1, -1, -1))
        out.append(sawItemR(b))
        b += 1
    return out[:n_items]

def lean_literal(t):
    if t == H.S:
        return "S"
    def arg(u):
        return "S" if u == H.S else "(" + lean_literal(u) + ")"
    return "app " + arg(H.L[t]) + " " + arg(H.R[t])

if __name__ == '__main__':
    print("prefix: T0 -> (26 head steps) -> R(0) . six items; then R(0) -> A(1,1) (1 head step)")
    for b in range(1, 11):
        print(f"cycle b={b}: starts at A({b},{b})")
        for j in range(b - 1, -1, -1):
            print(f"  countdown A({j+1},{b}) -> A({j},{b}) . item({j},{b})   (3 head steps)")
        print(f"  bottom    A(0,{b}) -> R({b}) . itemR({b})   (3 head steps)")
        print(f"  refill    R({b}) -> A({b+1},{b+1})   (1 head step)")
    print("PREFIX_ITEMS (Lean, bottom first):")
    for i, t in enumerate(PREFIX_ITEMS):
        print(f"  {i}: {lean_literal(t)}")
    print("PREFIX_ENGINES (Lean; m, s_m, engine above item m):")
    for m, (s_m, e) in enumerate(prefix_engines()):
        print(f"  {m}: s_{m} = {s_m}: {lean_literal(e)}")
