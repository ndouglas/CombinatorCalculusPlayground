# Stage 432 (reconnaissance): the engine of a 2-leaf-layer sawtooth, printed at every new permanent item with the
# `S S`-towers written symbolically (n@core = n layers `S S (.)` around core). Single process, no pool.
# Args: term (show() syntax), head steps, print range LO HI.
# Finding (2026-12-02): both resisting terms — the 14-leaf period-5 companion and the 16-leaf hold-out — run ONE
# engine, E(k, b, y) = S S (T'_k c) (T'_b c) y with c = S (S S) (S S) and T'_n the `S S`-tower, generic in the
# trailing argument y: the countdown round E(k+1, b, y) -> E(k, b, y), the bottom E(0, b, y) -> R(b, y) = c (T'_b c) y,
# the refill R(b, y) -> E(b-1, b+1, y). Items per round: 3 for y = S (S (S (S S))) S (the hold-out, period 3),
# 5 for y = S S c (the companion, period 5). Every item carries an engine state as an argument (the replay of §24).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
SS = H.app(H.S, H.S)

def layers2(t):
    """peel `S S (.)` layers: returns (count, core)"""
    n = 0
    while t != H.S and H.L[t] == SS:
        t = H.R[t]; n += 1
    return n, t

def describe(t, d=4):
    if t == H.S: return "S"
    n, core = layers2(t)
    if n: return f"{n}@" + describe(core, d)
    if d == 0: return f"<{H.LV[t]}>"
    return "S[" + ", ".join(describe(a, d - 1) for a in H.spine(t)) + "]"

def engine_states(t, steps):
    """(step, spine length, permanent-item count, engine spine, new item) at each step the item count changes"""
    us = H.head_items(t, steps)
    n = [len(H.spine(u)) for u in us]
    m = n[:]
    for s in range(len(n) - 2, -1, -1): m[s] = min(n[s], m[s + 1])
    q = [max(x - 3, 0) for x in m]
    out, last_q = [], -1
    for s in range(len(us)):
        if q[s] == last_q: continue
        sp = H.spine(us[s])
        item = sp[len(sp) - q[s]] if q[s] > max(last_q, 0) else None
        out.append((s, n[s], q[s], sp[: len(sp) - q[s]], item))
        last_q = q[s]
    return out

if __name__ == '__main__':
    term = sys.argv[1]; N = int(sys.argv[2]); LO = int(sys.argv[3]); HI = int(sys.argv[4])
    for s, n, q, eng, item in engine_states(parse(term), N):
        if not LO <= s < HI: continue
        tag = f"  ITEM {q} = {describe(item)[:160]}" if item is not None else ''
        print(f"step {s} spine {n} perm {q} eng S[{', '.join(describe(a) for a in eng)[:300]}]{tag}")
