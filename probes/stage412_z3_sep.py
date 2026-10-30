# Stage 412: SMT search for finite models of CL(S) separating BT-equal divergent pairs not joined by bounded search.
# Model of size k: table m : k x k -> k and s in k with  m(m(m(s,x),y),z) = m(m(x,z), m(y,z))  for all x,y,z.
# For each unresolved pair (t,u) ask z3 for such a model with value(t) != value(u), k = 4..KMAX.
import sys, itertools, time
from stage412_conv_probe import S, terms, normalizes, BT, reducts, show
import z3
def sep_model(t, u, k, timeout_ms):
    m = [[z3.Int(f"m_{i}_{j}") for j in range(k)] for i in range(k)]
    s = z3.Int("s")
    sol = z3.Solver(); sol.set("timeout", timeout_ms)
    for i in range(k):
        for j in range(k):
            sol.add(m[i][j] >= 0, m[i][j] < k)
    sol.add(s >= 0, s < k)
    def app(a, b):  # a, b : z3 Int in range(k) -> table lookup as nested ite
        e = z3.IntVal(0)
        for i in range(k):
            for j in range(k):
                e = z3.If(z3.And(a == i, b == j), m[i][j], e)
        return e
    X = [z3.IntVal(i) for i in range(k)]
    for x in X:
        sx = app(s, x)
        for y in X:
            sxy = app(sx, y)
            for z in X:
                sol.add(app(sxy, z) == app(app(x, z), app(y, z)))
    cache = {}
    def val(term):
        if term in cache: return cache[term]
        if term == S: v = s
        else:
            v = z3.Int(f"v{len(cache)}")
            sol.add(v == app(val(term[0]), val(term[1])))
        cache[term] = v
        return v
    sol.add(val(t) != val(u))
    r = sol.check()
    return r
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    B = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    LIMIT = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    div = [t for t in allt if not normalizes(t, 4000, 600)]
    classes = {}
    for t in div: classes.setdefault(BT(t, 10, 400), []).append(t)
    cache = {}
    def R(t):
        if t not in cache: cache[t] = reducts(t, B)
        return cache[t]
    unresolved = []
    for key, ts in classes.items():
        for t, u in itertools.combinations(ts, 2):
            if not (R(t) & R(u)): unresolved.append((t, u, key == 'bot'))
    print(f"unresolved BT_10-equal divergent pairs (<= {N} leaves, B={B}): {len(unresolved)}; trying the first {LIMIT} with models of size 4..{KMAX}")
    stats = {}
    t0 = time.time()
    for t, u, isbot in unresolved[:LIMIT]:
        res = 'none'
        for k in range(4, KMAX + 1):
            r = sep_model(t, u, k, 20000)
            if r == z3.sat: res = f'sep@{k}'; break
            if r == z3.unknown: res = f'timeout@{k}'; break
        stats[res] = stats.get(res, 0) + 1
        print(f"  {show(t)}  ~?  {show(u)}  [{'bot' if isbot else 'hnf'}]  -> {res}", flush=True)
    print("summary:", stats, f"({time.time()-t0:.0f}s)")
