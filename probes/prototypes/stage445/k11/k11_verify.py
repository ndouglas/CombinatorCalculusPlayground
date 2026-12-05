# verify the hand-derived Family 2 template on the canonical path of h8 #6321 LR to L levels:
#   epoch m >= 2: nodes N(j,m) = M_j M_m (j = m-1 .. 1) with item Y M_{j-1} M_m (j >= 2) / B_m (j = 1), then
#   B_m = M_{m+1} (M_m M_{m+1}) (Y M_0 M_m) with item Y M_0 M_m.  (hash-consed identity)
import sys, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import j10_lib
L = int(sys.argv[1])
t0 = time.time()
st, o = trace_nodes(T6321, 'LR', L, nodes=3_000_000)
A = Abbr(st, K=L + 5); M = A.M; app = st.app
def Yt(a, b): return app(app(Y, a), b)
def B(m): return app(app(M[m + 1], app(M[m], M[m + 1])), Yt(M[0], M[m]))
pred = []
m = 2
while len(pred) < L:
    for j in range(m - 1, 0, -1):
        pred.append((app(M[j], M[m]), Yt(M[j - 1], M[m]) if j >= 2 else B(m), 'N(%d,%d)' % (j, m)))
    pred.append((B(m), Yt(M[0], M[m]), 'B_%d' % m)); m += 1
U, C = o['U'], o['C']
ok = 0; bad = []
for l in range(6, len(U)):
    pu, pc, name = pred[l - 6]
    if U[l] == pu and (l >= len(C) or C[l] == pc): ok += 1
    else: bad.append((l + 1, name))
print('outcome', o['outcome'], o['why'], 'levels', o['levels'])
print('levels 7..%d matching the template exactly (node and item): %d / %d; mismatches %s' % (len(U), ok, len(U) - 6, bad[:5]))
print('last level', len(U), 'predicted', pred[len(U) - 7][2], '|u| =', st.SZ[U[-1]], 'kinds', ''.join(o['K'][-30:]))
print('live copies per node (last 12):', [counts(st, u)[1] for u in U[-12:]])
print('time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
