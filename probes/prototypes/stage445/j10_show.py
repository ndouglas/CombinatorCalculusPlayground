import sys
from j10_lib import *
t, pos, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
st, o = trace_nodes(t, pos, L)
print(o['outcome'], o['why'], o['levels'], 'y=', st.show(o['y']))
for l, u in enumerate(o['U']):
    c = o['C'][l] if l < len(o['C']) else None
    print('L%d |u|=%d %s' % (l + 1, st.SZ[u], st.show(u, 300)))
    if c is not None: print('   c |c|=%d hold=%s next=%s %s' % (st.SZ[c], o['hold'][l], o['K'][l] if l < len(o['K']) else '-', st.show(c, 300)))
