import json, sys
from collections import Counter
for fn in sys.argv[1:]:
    R = [json.loads(l) for l in open(fn)]
    print('=====', fn, 'runs', len(R), 'terms', len(set(r['tid'] for r in R)))
    print(' outcome', Counter(r['outcome'] for r in R).most_common())
    print(' stop', Counter(r['stop'] for r in R).most_common())
    E = [r for r in R if r['outcome'] == 'exposed']
    hs = sorted(r['hold'] for r in E)
    if hs:
        q = lambda p: hs[min(len(hs) - 1, int(p * len(hs)))]
        print(' hold: n=%d min %d med %d p90 %d p99 %d p999 %d max %d' % (len(hs), hs[0], q(.5), q(.9), q(.99), q(.999), hs[-1]))
        bins = [0, 1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 3001]
        print(' hold hist', [(bins[i], bins[i+1], sum(1 for h in hs if bins[i] <= h < bins[i+1])) for i in range(len(bins)-1)])
        print(' late', sum(r['late'] for r in E), ' still_there False', sum(1 for r in E if not r.get('still_there', True)))
        print(' shape', Counter(r['shape'] for r in E).most_common())
        print(' chan', Counter(r['chan'] for r in E).most_common())
        print(' chan x shape', Counter((r['chan'], r['shape']) for r in E).most_common(12))
        print(' hold==0 (initially in a permanent item)', sum(1 for r in E if r['hold'] == 0))
        # lemma R: E reached 0 before exposure?
        print(' E0_seen among exposed', sum(r['E0_seen'] for r in E), ' among hold>0', sum(1 for r in E if r['hold']>0), 'E0 seen & hold>0', sum(1 for r in E if r['hold']>0 and r['E0_seen']))
        top = sorted(E, key=lambda r: -r['hold'])[:8]
        for r in top: print('   long', r['hold'], r['tid'], r['path'], r['ystr'], r['shape'], r['chan'], 'Emax', r['E_max'], 'nroot', r['nroot'], 'late', r['late'])
    for o in ('held', 'nostep'):
        H = [r for r in R if r['outcome'] == o]
        for r in H[:15]: print('  ', o.upper(), r['tid'], r['path'], r['ystr'], r['stop'], r['steps'], 'Emin', r['E_min'], 'Emax', r['E_max'], 'E0', r['E0_seen'], 'pre', r['pre'])
    A = [r for r in R if r['outcome'] == 'absorbed']
    if A: print(' absorbed at step: max', max(r['absorbed'] for r in A), Counter(min(r['absorbed'], 10) for r in A).most_common())
