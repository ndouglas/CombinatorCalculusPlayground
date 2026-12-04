# g7: test the predicted exposure path of F(0,b,y): L0^(b+2).L1.L5, shape S S y, on the REAL twins; and check that
# every proper prefix of the path is a pair of head-divergent nodes (kinds agree) — a depth-(b+4) INF separation.
import sys, time, resource
import g7_hc as H, g7_lib as G
exec(open('g7_engines.py').read().split("H.freeze()")[0].replace("pair = sys.argv[1]; B2 = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000", "pair = 'P1'"))
H.freeze()
for b in range(0, int(sys.argv[1]) + 1):
    for j in (0,):
        H.reset(); t0 = time.time()
        y1 = parse(y1s); y2 = parse(y2s)
        sym = saw2F(j, b, Y)
        path = '.'.join(['L0'] * (b + 2) + ['L1', 'L5'])
        a = H.subst(sym, Y, y1); bb = H.subst(sym, Y, y2)
        try:
            rr = G.real_follow(a, bb, path)
            # symbolic check of the end node
            x = sym
            for st in path.split('.'): x = H.permanent_items(x, G.EXP_H)[:G.EXP_ITEMS][int(st[1:])]
            n = H.nf(x); shp = G.local_shape(n) if n is not None else None
        except H.BudgetExceeded: rr, shp = 'budget', None
        print(f'F({j},{b},y) path {path} depth {b+4}: real {rr} symbolic-end-shape {shp} nf={H.show(n,80) if n is not None else None} {time.time()-t0:.1f}s', flush=True)
print('maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
