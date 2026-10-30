# Stage 412 probe: CONVERTIBILITY OF NON-NORMALIZING PURE-S TERMS (the open core of RTA #97).
# Terms: 0 = S, (a, b) = application. S-rule: S x y z -> x z (y z).
# 1. enumerate closed S-terms with <= N leaves; split WN / "divergent" (leftmost-outermost run exceeds caps —
#    heuristic, as in every census here; for small N it matches Waldmann's automaton in practice).
# 2. Böhm-tree approximants BT_d: head-reduce at the root; spine length <= 2 is a hnf; root-active (cap) = ⊥.
# 3. joinability: BFS over reducts of leaf count <= B (finite by monotonicity); two terms are JOINED if the
#    bounded reduct sets meet. BT_d equality is a NECESSARY condition for convertibility (BT is a reduction
#    invariant, confluence), so only BT-equal pairs are tested.
# Output: per BT_d class of divergent terms, how many pairs are joined at bound B, how many not (unknown).
import sys, itertools, functools
sys.setrecursionlimit(1000000)
S = 0
def leaves(t):
    return 1 if t == S else leaves(t[0]) + leaves(t[1])
def terms(n):
    if n == 1: return [S]
    out = []
    for k in range(1, n):
        for a in terms(k):
            for b in terms(n - k):
                out.append((a, b))
    return out
def spine(t):
    args = []
    while t != S:
        args.append(t[1]); t = t[0]
    return args[::-1]            # t = S a1 a2 ... ak (every pure-S term's leftmost leaf is S)
def unspine(args):
    t = S
    for a in args: t = (t, a)
    return t
def head_step(t):
    """one head (root) reduction if the spine has >= 3 args, else None"""
    a = spine(t)
    if len(a) < 3: return None
    x, y, z = a[0], a[1], a[2]
    t2 = ((x, z), (y, z))                      # x z (y z)
    for w in a[3:]: t2 = (t2, w)               # ... a4 ... ak
    return t2
def hnf(t, cap):
    for _ in range(cap):
        u = head_step(t)
        if u is None: return t
        t = u
    return None
def BT(t, d, cap):
    if d == 0: return '*'
    h = hnf(t, cap)
    if h is None: return 'bot'
    a = spine(h)
    return ('S',) + tuple(BT(x, d - 1, cap) for x in a)
def lo_step(t):
    """leftmost-outermost step, or None"""
    if t == S: return None
    a = spine(t)
    if len(a) >= 3:
        return head_step(t)
    # no root redex: reduce the leftmost reducible argument
    for i, x in enumerate(a):
        y = lo_step(x)
        if y is not None:
            a2 = list(a); a2[i] = y
            return unspine(a2)
    return None
def normalizes(t, step_cap, size_cap):
    for _ in range(step_cap):
        u = lo_step(t)
        if u is None: return True
        if leaves(u) > size_cap: return False
        t = u
    return False
def one_steps(t):
    if t == S: return
    a, b = t
    # root redex?
    h = head_step(t)
    if h is not None: yield h
    for a2 in one_steps(a): yield (a2, b)
    for b2 in one_steps(b): yield (a, b2)
def reducts(t, B):
    seen = {t}; frontier = [t]
    while frontier:
        nxt = []
        for u in frontier:
            for v in one_steps(u):
                if leaves(v) <= B and v not in seen:
                    seen.add(v); nxt.append(v)
        frontier = nxt
    return seen
def show(t):
    if t == S: return 'S'
    a, b = t
    return show(a) + ' ' + (('(' + show(b) + ')') if b != S else 'S')
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    B = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    D = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    div = [t for t in allt if not normalizes(t, 4000, 600)]
    print(f"terms <= {N} leaves: {len(allt)}; divergent (heuristic): {len(div)}")
    classes = {}
    for t in div:
        classes.setdefault(BT(t, D, 400), []).append(t)
    print(f"BT_{D} classes among divergent terms: {len(classes)}")
    cache = {}
    def R(t):
        if t not in cache: cache[t] = reducts(t, B)
        return cache[t]
    tot_pairs = joined = 0
    for key, ts in sorted(classes.items(), key=lambda kv: -len(kv[1])):
        if len(ts) < 2: continue
        # union-find by joinability at bound B
        parent = {t: t for t in ts}
        def find(x):
            while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        pairs = 0; pj = 0
        for t, u in itertools.combinations(ts, 2):
            pairs += 1
            if R(t) & R(u):
                pj += 1; parent[find(t)] = find(u)
        comps = {}
        for t in ts: comps.setdefault(find(t), []).append(t)
        tot_pairs += pairs; joined += pj
        print(f"\nclass {key}: {len(ts)} terms, {pairs} pairs, joined@{B}: {pj}, components: {len(comps)}")
        for c in sorted(comps.values(), key=lambda c: -len(c))[:6]:
            print("   [" + "; ".join(show(t) for t in c[:4]) + (" ..." if len(c) > 4 else "") + f"] size {len(c)}")
    print(f"\nTOTAL BT-equal divergent pairs: {tot_pairs}; joined at B={B}: {joined}; unresolved: {tot_pairs - joined}")
