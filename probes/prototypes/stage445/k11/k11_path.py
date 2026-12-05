# print the canonical path of #6321 LR with G/M_k abbreviations; items too
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
L = int(sys.argv[1])
st, o = trace_nodes(T6321, 'LR', L)
A = Abbr(st)
print(o['outcome'], o['why'], o['levels'])
for l, u in enumerate(o['U']):
    c = o['C'][l] if l < len(o['C']) else None
    print('L%d |u|=%d u= %s' % (l + 1, st.SZ[u], A.show(u, 300)))
    if c is not None: print('    item hold=%s kind=%s c= %s' % (o['hold'][l], o['K'][l] if l < len(o['K']) else '-', A.show(c, 300)))
