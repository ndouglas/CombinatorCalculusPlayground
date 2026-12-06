import sys, time
sys.path.insert(0, '../..')
import stage447_sep as P, stage451_join as J
rows = P.read_set('q19.txt')
for i in map(int, sys.argv[1:]):
    a, b, lab = rows[i]
    t, u = P.parse(a), P.parse(b)
    h1 = P.head_normalise(t, 300, 200000)[0] is None
    h2 = P.head_normalise(u, 300, 200000)[0] is None
    t0 = time.time()
    r = J.desc_gf_join_dovetail(t, u, 1)
    print(i, lab, 'noHnf300', h1, h2, r.label(), r.stats.get('phase'), round(time.time() - t0, 1), flush=True)
