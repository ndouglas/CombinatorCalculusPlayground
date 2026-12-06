# GF-root alone with a longer ladder: per rung, verdict and seconds (scratch, diagnostics only)
import os, sys, time
sys.path.insert(0, os.environ.get('PROBES') or '../..')
import stage447_sep as P, stage450_gf as G
setp, i, B, nr = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
a, b, lab = P.read_set(setp)[i]
t, u = P.parse(a), P.parse(b)
bd = G.bounds_for(B)
print(lab, 'watch', [P.show(w) for w in G.watch(t, u)], flush=True)
for k, rung in enumerate(G.ladder(nr)):
    t0 = time.time()
    g = G.gf_separate(t, u, None, bd._replace(gf_rungs=1), [rung])
    print(k, rung, g.verdict, g.bounds_hit, (g.cert.nstates if g.cert else None), round(time.time() - t0, 1), flush=True)
    if g.verdict == 'separated':
        print('checked', P.check(g.cert, t, u)); break
