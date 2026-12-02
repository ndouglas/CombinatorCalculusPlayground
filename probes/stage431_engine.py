# Stage 431: the sawtooth engine as a two-parameter family. T0 = S S S (S (S S)) (S (S S)) S is head-divergent; its
# permanent stream is a 26-step prefix (six items) followed by cycles b = 1, 2, 3, ... (cycle b has b+1 items; the brief expected b = 0, but sawR(0) refills straight into cycle 1)  Each countdown round is 3 head
# steps, each refill 1 head step. Tower index convention: the fixed tower is tower(b+1, W), so b starts at 0.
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

def tower_notation(t):
    return H.show(t)

if __name__ == '__main__':
    for b in range(0, 11):
        print(f"b={b}")
        print(f"  refill   R({b}) -> A({b+1},{b+1})")
        print(f"  countdown A(k+1,{b}) -> A(k,{b}) . item(k,{b}) for k = 0..{b+1} (3 head steps each)")
        print(f"  bottom   A(0,{b}) -> R({b}) . itemR({b}) (3 head steps)")
        print(f"  items of cycle {b}: " + ", ".join([f"item({j},{b})" for j in range(b - 1, -1, -1)] + [f"itemR({b})"]))
    print("PREFIX_ITEMS (Lean, bottom first):")
    for i, t in enumerate(PREFIX_ITEMS):
        print(f"  {i}: {lean_literal(t)}")
