# g7: the 6 NOT-EXPOSED n=7 contexts: where is the unapplied Y?  Longer horizons; real lazy 1e4/1e5; conv.
import sys, time, resource
import g7_hc as H, g7_lib as G
from g7_hc import Y, parse
y1s, y2s = G.install('P1'); H.freeze()
CT = sys.argv[1:]
for c in CT:
    H.reset(); t0 = time.time()
    sym = parse(c)
    print('===', c)
    for K in (300, 1000, 3000):
        us = H.head_items(sym, K)
        u = us[-1]; sp = H.spine(u)
        uapos = [i for i, a in enumerate(sp) if G.ua(a)]
        print(f'  head state {len(us)-1}: spine {len(sp)}, args with unapplied Y at positions (top=0) {uapos[:10]}{"…" if len(uapos)>10 else ""}; head-arg sizes {[H.LV[a] for a in sp[:4]]}')
        if K == 300: print('   state:', H.show(u, 300))
    its = H.permanent_items(sym, 3000)
    print('  permanent items (K=3000):', len(its), 'with unapplied Y:', [i for i, a in enumerate(its) if G.ua(a)][:10])
    # shape of operator part over time
    for k in (10, 50, 100, 200):
        u = H.head_items(sym, k)[-1]; sp = H.spine(u)
        print(f'  t={k}: top args', [H.show(a, 60) for a in sp[:4]])
    a = H.subst(sym, Y, parse(y1s)); b = H.subst(sym, Y, parse(y2s))
    for B in (10_000, 100_000):
        try:
            r, s = G.timed(120, H.lazy_compare, a, b, B)
            print('  real lazy', B, r if r == 'TIMEOUT' else (r[0], r[1], G.pathstr(r[2][0]) if r[2] else None), s, 's')
        except H.BudgetExceeded as e: print('  real lazy budget', e)
    print('  cert', G.timed(60, G.cert, sym), ' conv', G.timed(60, H.conv, a, b, 200, 8), f'{time.time()-t0:.0f}s', flush=True)
print('maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
