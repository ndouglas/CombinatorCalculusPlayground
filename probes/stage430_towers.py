# Stage 430: the peeling tree of sawtooth items. For the three sawtooth families of Stages 417/418, describe each
# permanent item as a tower (layer counts of its spine arguments), print the peeling tree of the items around a refill
# as the lazy comparison sees it (nf / hnf / no-hnf nodes), and for pairs of items at distance 1..4 — inside a
# countdown and straddling a refill — record the depth, path and node kinds of the first difference.
# Question for the sawtooth theorem: is the layer count visible at a bounded peeling depth, and in which kind of
# node — a normalizing component (certificate no_recurrence_of_nf_ne, no heuristic) or only a head-divergent one
# (certificate no_recurrence_of_not_joinable + peeling, modulo the hnf cap)?
import sys
from collections import deque
import stage416_hc as H
from stage417_decreasing import parse

FAMILIES = ["S S S (S (S S)) (S (S S)) S", "S (S S S) S (S (S S) (S S))", "S (S (S S S)) S (S (S S) (S S))"]
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2000        # head steps of the stream
D = int(sys.argv[2]) if len(sys.argv) > 2 else 3           # peeling-tree print depth
BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 20000  # lazy-compare budget (nodes)

SS = H.app(H.S, H.S)
S_SS = H.app(H.S, SS)
def layers3(t):
    """nested 3-leaf constructors: T_n u = S (S S) (T_{n-1} u); returns (n, core)"""
    n = 0
    while t != H.S and H.L[t] == S_SS:
        n += 1; t = H.R[t]
    return n, t
def layers2(t):
    """nested 2-leaf constructors S S (·)"""
    n = 0
    while t != H.S and H.L[t] == SS:
        n += 1; t = H.R[t]
    return n, t
def describe(t, lay, d=3):
    """recursive: n@(core) for a tower of n layers, S[args…] for a spine, cut at depth d"""
    if t == H.S: return "S"
    n, core = lay(t)
    if n: return f"{n}@" + describe(core, lay, d)
    if d == 0: return f"<{H.LV[t]}>"
    return "S[" + ", ".join(describe(a, lay, d - 1) for a in H.spine(t)) + "]"
def label(k):
    if k[0] == 'N': return f"NF size {H.LV[k[1]]}: {H.show(k[1])[:40]}"
    if k[0] == 'H': return f"HNF {k[1]} args"
    return f"no-hnf, {k[1]} items"
def tree(t, d, lay, indent=1, maxw=5):
    k, ch = H.node(t)
    print("  " * indent + f"{label(k)}   [{describe(t, lay)} size {H.LV[t]}]")
    if d > 0:
        for c in ch[:maxw]: tree(c, d - 1, lay, indent + 1, maxw)
        if len(ch) > maxw: print("  " * (indent + 1) + f"… {len(ch) - maxw} more children")
def first_difference(t, u, budget):
    q = deque([(t, u, 0, ())]); n = 0
    while q and n < budget:
        x, y, d, path = q.popleft(); n += 1
        if x == y: continue
        kx, cx = H.node(x); ky, cy = H.node(y)
        if kx != ky: return ('differs', n, d, path, label(kx), label(ky))
        for j, (a, b) in enumerate(zip(cx, cy)): q.append((a, b, d + 1, path + (j,)))
    return ('agree', n, None, None, None, None)

def first_difference_dfs(t, u, budget, maxdepth=400):
    """depth-first, first child first: a tower applied to arguments peels one layer per hnf level along the
    first-component path, so a count difference should sit at depth ~ count on that path"""
    stack = [(t, u, 0, ())]; n = 0; deepest = 0
    while stack and n < budget:
        x, y, d, path = stack.pop(); n += 1; deepest = max(deepest, d)
        if x == y or d > maxdepth: continue
        kx, cx = H.node(x); ky, cy = H.node(y)
        if kx != ky: return ('differs', n, d, path, label(kx), label(ky))
        for j in range(min(len(cx), len(cy)) - 1, -1, -1): stack.append((cx[j], cy[j], d + 1, path + (j,)))
    return ('agree', n, deepest, None, None, None)

if __name__ == '__main__':
  for fam, lay in zip(FAMILIES, [layers3, layers2, layers2]):
        H.reset(); t = parse(fam)
        items = H.permanent_items(t, K); sz = [H.LV[c] for c in items]
        # a refill is an upward jump after a run of at least MINRUN sizes decreasing at lag q (q = 1: plain countdown;
        # q = 4: the period-4 block countdown of the second and third families)
        MINRUN = 8; refills = []
        for q in (1, 4):
            refills = []; run = 0
            for i in range(q, len(sz)):
                if sz[i] < sz[i - q]: run += 1
                else:
                    if run >= MINRUN * q: refills.append(i)
                    run = 0
            if len(refills) >= 2: break
        print(f"\n=== {fam}: {len(items)} items in {K} steps; refills (after a countdown of >= {MINRUN} items at lag {q}) at items {refills[-6:]}", flush=True)
        if len(refills) < 2: print('  fewer than two refills found'); continue
        r = refills[-2]
        print(f"  items around the refill at {r} (layer counts per spine argument):")
        for i in range(max(r - 3, 0), min(r + 5, len(items))):
            print(f"    item {i:4d} size {sz[i]:4d}: {describe(items[i], lay)}")
        print(f"  peeling tree of item {r} (depth {D}):"); tree(items[r], D, lay)
        print(f"  peeling tree of item {r + 1} (depth {D}):"); tree(items[r + 1], D, lay)
        print(f"  first differences (budget {BUDGET} nodes):")
        pairs = [(i, i + p) for p in (1, 2, 3, 4) for i in (r + 1, r + 6, r - 2)]
        for i, j in pairs:
            if i < 0 or j >= len(items): continue
            tag = "straddles refill" if i < r <= j else "inside countdown"
            res, n, d, path, kx, ky = first_difference(items[i], items[j], BUDGET)
            if res == 'differs':
                print(f"    ({i}, {j}) {tag}: BFS differs at node {n}, depth {d}, path {path}: {kx} vs {ky}", flush=True)
            else:
                print(f"    ({i}, {j}) {tag}: BFS agree through {n} nodes", flush=True)
            res, n, d, path, kx, ky = first_difference_dfs(items[i], items[j], BUDGET)
            if res == 'differs':
                print(f"    ({i}, {j}) {tag}: DFS differs at node {n}, depth {d}, path {''.join(map(str, path))[:120]}: {kx} vs {ky}", flush=True)
            else:
                print(f"    ({i}, {j}) {tag}: DFS agree through {n} nodes (deepest {d})", flush=True)
