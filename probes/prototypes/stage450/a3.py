import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as SP
Y1 = SP.parse('S (S (S S) S) (S S S)'); Y2 = SP.parse('S (S S (S S S)) (S (S S S) S)')
EY = SP.subterms(Y1, set()) | SP.subterms(Y2, set())
rows = [l.rstrip('\n').split(' | ') for l in open('ex32.txt') if not l.startswith('#')]
i = int(sys.argv[1]); K = int(sys.argv[2])
t, u = SP.parse(rows[i][0]), SP.parse(rows[i][1])
bud = SP.Budget(v_maxst=20000, maxtr=400000, maxcf=10**8, tmax=100)
C, sv, q1, q2 = SP._v_complete(t, u, SP._Abs(K, EY, [Y1, Y2]), bud)
def sh(v):
    return v if isinstance(v, str) else '(' + sh(v[0]) + ' ' + sh(v[1]) + ')'
print('states', len(C.V))
for q in (q1, q2):
    tag, tr, f = C.V[q]; print(q, 'flags', f, sh(tr))
flags = {}
for v in C.V: flags[v[2]] = flags.get(v[2], 0) + 1
print('flag histogram', flags)
reach = C.common_pairs(sv)
print('reach', len(reach), 'mixed-flag pairs', sum(1 for (a, b) in reach if C.V[a][2] != C.V[b][2]))
