# classify the J10 hard residue (j10_hard.tsv): canonical path to LEVELS levels; a level node is a TWO-TOWER node if,
# after stripping k <= 3 trailing arguments, it is F X1 X2 with X1 = F^a B, X2 = F^c B (same F, same base B, B not an
# F-application, c >= 1).  Report per run: the dominant (F, B) signature, its share of the late nodes, k, the max
# heights, whether F / B carry the planted Y, and the outcome.
import sys, json, time, resource
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
LEVELS = int(sys.argv[1]); start, count, outf = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]

def tower(st, z, F):
    h = 0
    while z >= NATOMS and st.L[z] == F: z = st.R[z]; h += 1
    return h, z

def two_tower(st, u):
    for k in range(4):
        core = u
        for _ in range(k):
            if core < NATOMS: break
            core = st.L[core]
        if core < NATOMS or st.L[core] < NATOMS: continue
        X2 = st.R[core]; F = st.L[st.L[core]]; X1 = st.R[st.L[core]]
        a, b1 = tower(st, X1, F); c, b2 = tower(st, X2, F)
        if b1 == b2 and c >= 1: return (F, b1, k, a, c)
    return None

T = terms_all()
rows = [l.rstrip('\n').split('\t') for l in open(SP + '/j10/j10_hard.tsv')][start:start + count]
t0 = time.time()
with open(outf, 'a') as fh:
    for s, tid, path in rows:
        st, o = trace_nodes(T[tid], path, LEVELS, nodes=1_000_000)
        late = o['U'][20:]
        sig = Counter(); hmax = 0; ks = Counter()
        for u in late:
            r = two_tower(st, u)
            if r: sig[(r[0], r[1])] += 1; hmax = max(hmax, r[3], r[4]); ks[r[2]] += 1
        rec = dict(set=s, tid=tid, path=path, term=T[tid], outcome=o['outcome'], why=o['why'], levels=o['levels'], late=len(late))
        if sig:
            (F, B), n = sig.most_common(1)[0]
            rec.update(share=round(n / max(1, len(late)), 2), F=st.show(F, 80), B=st.show(B, 80), F_Y=bool(st.UA[F] or F == Y or 'Y' in st.show(F, 400)),
                       B_Y='Y' in st.show(B, 400), hmax=hmax, k=dict(ks), live_last=counts(st, o['U'][-1])[1])
        else: rec.update(share=0)
        fh.write(json.dumps(rec) + '\n'); fh.flush()
        del st, o
print('done', start, len(rows), 'time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
