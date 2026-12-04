# g7 part B(ii): every context over {S, hole} with n leaves (all holes the same twin), slice [a, b) of the
# deterministic enumeration.  Directed exposure search + real path-follow; NOT-EXPOSED -> cert, lazy.
# Usage: g7_ctx.py PAIR n a b out.jsonl
import sys, time, json, resource, itertools
import g7_hc as H, g7_lib as G
from g7_hc import S, Y, app, parse
pair, n, a0, b0, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
y1s, y2s = G.install(pair)
H.freeze()
def shapes(n):
    if n == 1: return ['L']
    return [(f, x) for k in range(1, n) for f in shapes(k) for x in shapes(n - k)]
def build(s, it):
    if s == 'L': return Y if next(it) else S
    f = build(s[0], it); return app(f, build(s[1], it))
def enum(n):
    for s in shapes(n):
        for labels in itertools.product((0, 1), repeat=n):
            if any(labels): yield s, labels
t0 = time.time()
with open(out, 'a') as f:
    for idx, (s, labels) in enumerate(enum(n)):
        if idx < a0: continue
        if idx >= b0: break
        H.reset(); t1 = time.time()
        try:
            sym = build(s, iter(labels)); name = H.show(sym)
            r = G.analyse2(sym, parse(y1s), parse(y2s), 0, 0, 600, (20, 15, 10, 30))
        except H.BudgetExceeded: r = {'cls': 'budget'}; name = '?'
        r.update({'pair': pair, 'n': n, 'idx': idx, 'ctx': name, 'sec': round(time.time() - t1, 1)})
        f.write(json.dumps(r) + '\n'); f.flush()
        if time.time() - t0 > 540: print('STOP-EARLY at', idx + 1); break
print(pair, n, a0, b0, '%.0fs' % (time.time() - t0), 'maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20), flush=True)
