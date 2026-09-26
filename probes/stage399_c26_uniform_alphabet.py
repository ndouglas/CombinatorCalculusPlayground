# Stage 399b (C26) Q1/Q2: CAN A FINITE, STATE-FREE CELL ALPHABET SUSTAIN ITERATED HALVING?
# Abstract model of the P/K layer (verified concretely in stage399_c26_halving.py): a readable word
# is a sequence of pairs (P_x, K), x from a finite set of P-types; P_x pushes a FIXED cell f(x), which
# is either K or some P-type (pay(a) pushes cell(a, B) regardless of B). A pass over c copies of the
# word read onto one shared back word (Q2's x c) pushes [f(x_1..x_m)] c times; the new word is that push
# sequence reversed (stack, top first) and must again be (P, K)* to be readable in F1.
# Census: every alphabet of t P-types (t = 1..3), every f, copies c = 1..3, every start word of
# 1..L pairs; count readable generations (cap G). For c = 2 (length-preserving) look for a word
# whose generations cycle (sustained forever). Hand argument predicted: generations <= t + 1 for c = 1.
import itertools
import sys
L, G = (8, 16) if len(sys.argv) < 2 else (int(sys.argv[1]), 16)
TS = (1, 2, 3) if len(sys.argv) < 3 else tuple(range(1, int(sys.argv[2]) + 1))
def step(w, f, c):
    pushes = [f[x] for x in w] * c
    new = pushes[::-1]
    if len(new) % 2: return None
    if any(new[i] == 'K' for i in range(0, len(new), 2)): return None
    if any(new[i] != 'K' for i in range(1, len(new), 2)): return None
    return tuple(new[0::2])
for c in (1, 2, 3):
    for t in TS:
        types = list(range(t)); best = (0, None); cyc = None
        for fv in itertools.product(types + ['K'], repeat=t):
            f = dict(zip(types, fv))
            for m in range(1, L + 1):
                for w in itertools.product(types, repeat=m):
                    g, cur, seen = 0, w, {w}
                    while g < G:
                        nxt = step(cur, f, c)
                        if nxt is None or len(nxt) == 0: break
                        g += 1
                        if nxt in seen and cyc is None: cyc = (w, fv)
                        if nxt in seen: g = G; break
                        seen.add(nxt); cur = nxt
                        if len(cur) > 64: break
                    if g > best[0]: best = (g, (w, fv))
        print(f"copies c={c}, P-types t={t}: max readable generations {best[0]} (cap {G}) "
              f"from start words <= {L} pairs; example {best[1]}; sustained cycle: {cyc}")
