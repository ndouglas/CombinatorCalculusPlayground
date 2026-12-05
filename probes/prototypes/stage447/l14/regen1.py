# Regenerate the Stage 413 <=11-leaf refuted pairs (single process). Phase 1: divergent terms and INF_4 classes.
import sys, time, pickle
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
from stage412_conv_probe import terms, show
import stage413_inf as I
N = int(sys.argv[1]); t0 = time.time()
allt = [t for n in range(1, N + 1) for t in terms(n)]
divs = [t for t in allt if I.nf(t) is None]
print(len(allt), 'terms; divergent', len(divs), f'{time.time()-t0:.0f}s', flush=True)
I.reset()
classes = {}
for i, t in enumerate(divs):
    classes.setdefault(I.INF(t, 4), []).append(t)
    if i % 500 == 0: I.reset(); print(i, f'{time.time()-t0:.0f}s', flush=True)
jobs = [v for v in classes.values() if len(v) >= 2]
print('classes', len(classes), 'multi', len(jobs), 'pairs', sum(len(v)*(len(v)-1)//2 for v in jobs), f'{time.time()-t0:.0f}s')
pickle.dump(jobs, open(f'classes{N}.pkl', 'wb'))
