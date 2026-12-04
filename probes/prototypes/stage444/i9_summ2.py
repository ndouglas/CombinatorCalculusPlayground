import json, sys
from collections import Counter
for fn in sys.argv[1:]:
    R = [json.loads(l) for l in open(fn)]
    E = [r for r in R if r['outcome'] == 'exposed' and r['hold'] > 0]
    print('=====', fn, 'exposed hold>0:', len(E))
    for key in ('E_incdec', 'Eroot_incdec', 'TopD_incdec', 'TopU_incdec', 'C_incdec'):
        steps_inc = sum(r[key][0] for r in E); steps_dec = sum(r[key][1] for r in E)
        runs_noninc = sum(1 for r in E if r[key][0] == 0)
        print('  %-13s runs never increasing %d/%d ; increase-steps %d decrease-steps %d' % (key, runs_noninc, len(E), steps_inc, steps_dec))
    print('  nroot before exposure', sorted(Counter(r['nroot'] for r in E).items()))
    print('  Emax before exposure', sorted(Counter(r['E_max'] for r in E).items()))
    print('  Eroot sequences sample', [r['Eroot'] for r in E if r['Eroot_incdec'][0] > 0][:6])
    # correlations
    import statistics as st
    def corr(xs, ys):
        try: return round(st.correlation(xs, ys), 3)
        except Exception: return None
    hs = [r['hold'] for r in E]
    print('  corr(hold, depth)', corr(hs, [r['depth'] for r in E]), ' corr(hold, ysize)', corr(hs, [r['ysize'] for r in E]),
          ' corr(hold, slope)', corr(hs, [r['slope'] or 0 for r in E]), ' corr(hold, copies)', corr(hs, [r['copies'] for r in E]),
          ' corr(hold, Emax)', corr(hs, [r['E_max'] or 0 for r in E]), ' corr(hold,nroot)', corr(hs, [r['nroot'] for r in E]))
    byd = {}
    for r in E: byd.setdefault(r['depth'], []).append(r['hold'])
    print('  hold by position depth (n, mean, max):', [(d, len(v), round(sum(v)/len(v),1), max(v)) for d, v in sorted(byd.items())])
    A = [r for r in R if r['outcome'] == 'absorbed']
    print('  absorbed by depth', sorted(Counter(r['depth'] for r in A).items())[:12])
