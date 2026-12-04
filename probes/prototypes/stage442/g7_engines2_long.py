# g7 part B(i) v2: directed exposure search.  Usage: g7_engines2.py PAIR start stop out.jsonl [lazyB] [deepB]
import sys, time, json, resource
import g7_hc as H, g7_lib as G
exec(open('g7_engines.py').read().split("print(pair, len(ctxs)")[0].replace("pair = sys.argv[1]; B2 = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000", "pair = sys.argv[1]"))
a0, b0, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
lazyB = int(sys.argv[5]) if len(sys.argv) > 5 else 10_000; deepB = int(sys.argv[6]) if len(sys.argv) > 6 else 100_000
t0 = time.time()
with open(out, 'a') as f:
    for idx in range(a0, min(b0, len(ctxs))):
        fam, name, fn = ctxs[idx]
        H.reset(); t1 = time.time()
        try:
            y1 = parse(y1s); y2 = parse(y2s); sym = fn()
            r = G.analyse2(sym, y1, y2, lazyB, deepB, 600, (int(sys.argv[7]), 60, 30, 120))
        except H.BudgetExceeded as e: r = {'cls': 'budget'}
        r.update({'pair': pair, 'idx': idx, 'fam': fam, 'ctx': name, 'sec': round(time.time() - t1, 1)})
        f.write(json.dumps(r) + '\n'); f.flush()
print(pair, a0, b0, len(ctxs), '%.0fs' % (time.time() - t0), 'maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
