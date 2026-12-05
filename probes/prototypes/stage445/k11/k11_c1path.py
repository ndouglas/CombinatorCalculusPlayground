# candidate 1 (twin): canonical path with abbreviations T = S (S S), B = S (S (S Y)), Q_0 = S B T, Q_k = T^k Q_0
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
TW1 = 'S (S (S S) S) (S S S)'
ctx, path, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
base = sys.argv[4] if len(sys.argv) > 4 else 'S (S (S (S Y))) (S (S S))'
st, o = trace_nodes(ctx.replace('H', '(' + TW1 + ')'), path, L)
T = st.parse('S (S S)'); Q = [st.parse(base)]
for i in range(80): Q.append(st.app(T, Q[-1]))
tab = {T: 'T'}
for i, q in enumerate(Q): tab[q] = 'Q%d' % i
tab[st.parse('S (S (S Y))')] = 'B'
class A2(Abbr):
    def __init__(s): s.st = st; s.tab = tab
A = A2()
print(o['outcome'], o['why'], o['levels'])
for l, u in enumerate(o['U']):
    print('L%d live=%d u= %s' % (l + 1, counts(st, u)[1], A.show(u, 200)))
    if l < len(o['C']): print('    item %s c= %s' % (o['hold'][l], A.show(o['C'][l], 200)))
