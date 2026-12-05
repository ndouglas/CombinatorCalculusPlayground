import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
TW1 = 'S (S (S S) S) (S S S)'
ctx, path, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
st, o = trace_nodes(ctx.replace('H', '(' + TW1 + ')'), path, L)
print(o['outcome'], o['why'], o['levels'], o.get('shape'))
for l, u in enumerate(o['U']):
    print('L%d |u|=%d live=%d u= %s' % (l + 1, st.SZ[u], counts(st, u)[1], st.show(u, 160)))
    if l < len(o['C']): print('    item %s kind=%s c= %s' % (o['hold'][l], o['K'][l] if l < len(o['K']) else '-', st.show(o['C'][l], 160)))
