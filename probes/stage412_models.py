# Stage 412: FINITE-MODEL SEPARATION of BT-equal divergent S-term pairs not joined by bounded search.
# A finite magma (M, ·) with an element s satisfying  s·x·y·z = (x·z)·(y·z)  for all x, y, z  is a model of CL(S):
# convertible terms get equal values, so unequal values is a PROOF of non-convertibility. Enumerate all magmas of
# size <= 3 (with every choice of s), keep the models, and evaluate.
import sys, itertools
from stage412_conv_probe import S, terms, normalizes, BT, reducts, show, leaves
def models(k):
    out = []
    cells = [(i, j) for i in range(k) for j in range(k)]
    for tbl in itertools.product(range(k), repeat=k * k):
        m = {c: v for c, v in zip(cells, tbl)}
        for s in range(k):
            ok = True
            for x in range(k):
                sx = m[(s, x)]
                for y in range(k):
                    sxy = m[(sx, y)]
                    for z in range(k):
                        if m[(sxy, z)] != m[(m[(x, z)], m[(y, z)])]:
                            ok = False; break
                    if not ok: break
                if not ok: break
            if ok: out.append((m, s))
    return out
def value(t, m, s):
    if t == S: return s
    return m[(value(t[0], m, s), value(t[1], m, s))]
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    B = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    D = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    mods = [md for k in range(1, K + 1) for md in models(k)]
    print(f"models of CL(S) of size <= {K}: {len(mods)}")
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    div = [t for t in allt if not normalizes(t, 4000, 600)]
    classes = {}
    for t in div: classes.setdefault(BT(t, D, 400), []).append(t)
    cache = {}
    def R(t):
        if t not in cache: cache[t] = reducts(t, B)
        return cache[t]
    joined = separated = unknown = 0
    examples = []
    for key, ts in classes.items():
        for t, u in itertools.combinations(ts, 2):
            if R(t) & R(u): joined += 1; continue
            sep = any(value(t, m, s) != value(u, m, s) for m, s in mods)
            if sep: separated += 1
            else:
                unknown += 1
                if len(examples) < 12: examples.append((t, u, key))
    print(f"BT_4-equal divergent pairs (<= {N} leaves): joined@{B} {joined}, separated by a model {separated}, UNKNOWN {unknown}")
    for t, u, key in examples:
        print("  unknown:", show(t), " ~? ", show(u), " BT:", 'bot' if key == 'bot' else 'non-bot')
