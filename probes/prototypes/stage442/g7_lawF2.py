# g7: for F(j,b,Y), search paths L0^k . L1 . L_i (k <= 16) for the first INF position holding an unapplied Y
# (symbolic, Y-rule), then verify on the real twins with real_follow.  Usage: g7_lawF2.py PAIR jmax bmax
import sys, time, resource
import g7_hc as H, g7_lib as G
src = open('g7_engines.py').read().split("H.freeze()")[0].replace("pair = sys.argv[1]; B2 = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000", "pair = sys.argv[1]")
exec(src)
H.freeze()
def items(x): return H.permanent_items(x, G.EXP_H)[:G.EXP_ITEMS]
for j in range(0, int(sys.argv[2]) + 1):
    for b in range(0, int(sys.argv[3]) + 1):
        H.reset(); t0 = time.time(); found = None
        try:
            sym = saw2F(j, b, Y); x = sym; k = 0
            while k <= 16 and found is None:
                its = items(x)
                if len(its) > 1:
                    its1 = items(its[1])
                    for i, c in enumerate(its1):
                        if G.ua(c):
                            n = H.nf(c)
                            if n is not None and G.ua(n): found = (k, i, G.local_shape(n)); break
                    if found is None and G.ua(its[1]) and len(its1) and not any(G.ua(c) for c in its1): pass
                x = its[0]; k += 1
            if found:
                path = '.'.join(['L0'] * found[0] + ['L1', 'L%d' % found[1]])
                rr = G.real_follow(H.subst(sym, Y, parse(y1s)), H.subst(sym, Y, parse(y2s)), path)
                print(f'{pair} F({j},{b},y): depth {found[0]+2} path {path} shape {found[2]} real {rr} {time.time()-t0:.1f}s', flush=True)
            else: print(f'{pair} F({j},{b},y): no L0^k.L1.Li exposure for k<=16 {time.time()-t0:.1f}s', flush=True)
        except H.BudgetExceeded: print(f'{pair} F({j},{b},y): budget', flush=True)
print('maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
