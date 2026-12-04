# i9 driver: python3 i9_drive.py SRC START COUNT N POSCAP OUT [seed]
import sys, json, time, random, resource
sys.setrecursionlimit(100000)
from i9_lib import Store, positions, replace_at, run, analyse, Y, S
src, start, count, N, poscap, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
SP = '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/'
def load():
    if src == 'h8':
        return [(l.split('\t')[0], l.split('\t')[2].strip()) for l in open(SP + 'h8_nohnf11.tsv')]
    if src == 'a3':
        import re
        return [('a3_%d' % i, re.sub(r'\bv[1-9][0-9]*\b', 'v1', l.split('\t')[1].strip())) for i, l in enumerate(open(SP + 'a3_terms.txt')) if l.startswith('not-tower')]
    if src == 'rnd':
        return [(l.split('\t')[0], l.split('\t')[1].strip()) for l in open(SP + 'i9_rnd14.tsv')]
    if src == 'lit':
        return [('lit%d' % i, l.strip()) for i, l in enumerate(open(sys.argv[7])) if l.strip()]
terms = load()[start:start + count]
t0 = time.time()
with open(out, 'a') as f:
    for tid, s in terms:
        st = Store()
        t = st.parse(s)
        ps = positions(st, t)
        if len(ps) > poscap:
            step = len(ps) / poscap
            ps = [ps[int(i * step)] for i in range(poscap)]
        for path, sub, depth in ps:
            if st.SZ[sub] > 200_000: continue
            m = replace_at(st, t, path, Y)
            r = run(st, m, sub, N)
            a = analyse(st, r)
            a.update(src=src, tid=tid, path=path, depth=depth, ysize=st.SZ[sub], ystr=st.show(sub, 60), npos=len(ps))
            f.write(json.dumps(a) + '\n')
        del st
rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6
print('done', src, start, count, 'time %.1f s' % (time.time() - t0), 'peak RSS %.0f MB' % rss)
