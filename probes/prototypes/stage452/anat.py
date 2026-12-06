import sys, os
sys.path.insert(0, os.environ.get('PROBES') or '../..')
import stage447_sep as P, stage449_desc as D, stage450_gf as G
rows = P.read_set(sys.argv[1])
for i in map(int, sys.argv[2:]):
    a, b, lab = rows[i]
    t, u = P.parse(a), P.parse(b)
    print(i, lab, 'watch:', [P.show(w) for w in G.watch(t, u)])
    r = G.desc_gf(t, u, G.bounds_for(1))
    print('  ', r.label(), {k: v for k, v in r.stats.items() if k != 'join'})
    S0 = D._Search(G.bounds_for(1))
    print('   split t:', S0.split(t)[1] if S0.split(t)[0] is not None else S0.split(t))
    a2, s1 = S0.split(t); b2, s2 = S0.split(u)
    if a2 is not None and b2 is not None:
        print('   E==F', a2[0] == b2[0], 'args', P.show(a2[1])[:60], '|', P.show(b2[1])[:60])
        try:
            C, sv, qE, qF = P._g_complete(a2[0], b2[0], 0, S0.bud)
            print('   G0(E,F) states', len(C.V))
        except P.Cap as e:
            print('   G0(E,F) cap', e)
