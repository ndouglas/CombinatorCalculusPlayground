import json, sys
from collections import Counter
R = [json.loads(l) for l in open(sys.argv[1])]
print('runs', len(R))
print('outcome@40', Counter((r['outcome'], r['why']) for r in R).most_common())
for s in ('h8', 'rnd', 'a3'):
    print(' ', s, Counter((r['outcome'], r['why']) for r in R if r['set'] == s).most_common())
und = [r for r in R if r['why'] == 'levels']
dec = [r for r in R if r['why'] != 'levels']
print('decided levels', sorted(Counter(r['levels'] for r in dec).items()))
print('undecided', len(und), 'terms', len({r['tid'] for r in und}))
def live_last(r): return r['lc'][-1][1]
def live_late(r):  # live copies in all late nodes (second half)
    n = len(r['lc']); return [x[1] for x in r['lc'][n // 2:]]
for name, G in (('undecided', und), ('decided', dec)):
    print('==', name, len(G))
    print('  live copies 0 in every late node:', sum(1 for r in G if all(v == 0 for v in live_late(r))))
    print('  live copies 0 at last node      :', sum(1 for r in G if live_last(r) == 0))
    a = [r for r in G if r['a2']]
    print('  analysed', len(a), ' all late nodes grown-repeat:', sum(1 for r in a if r['a2']['grown'] == r['a2']['late']),
          ' >= 90%:', sum(1 for r in a if r['a2']['grown'] >= 0.9 * r['a2']['late']))
    print('  rmax dist', sorted(Counter(min(r['a2']['rmax'], 10) for r in a).items()))
    print('  late nodes with an r>=2 tower hole: frac>=0.5:', sum(1 for r in a if r['a2']['towers2'] >= 0.5 * r['a2']['late']))
    print('  classes dist', sorted(Counter(min(r['a2']['classes'], 20) for r in a).items()))
    print('  fixed-p template (v1)', sum(1 for r in G if r['an'].get('best')), Counter(r['an']['best']['p'] for r in G if r['an'].get('best')))
    print('  usz last: ', sorted(Counter(min(r['usz'][-1] // 100 * 100, 2000) for r in G).items()))
    F = Counter()
    for r in a:
        for k, v in r['a2']['towerF'].items(): F[k] += 1
    print('  top tower F (runs):', F.most_common(12))
