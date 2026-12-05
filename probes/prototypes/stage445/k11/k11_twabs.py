# targeted absorption (j10_absorb) + deeper certification on the canonical nodes of one twin context
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
from k11_cert import Cert
import j10_absorb
TW1 = 'S (S (S S) S) (S S S)'
ctx, path, L, dep = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
st, o = trace_nodes(ctx.replace('H', '(' + TW1 + ')'), path, L, nodes=2_000_000)
sub = o['y']
C = Cert(st, sub, cands=6)
with D._deep():
    for l, u in enumerate(o['U']):
        try: a = j10_absorb.absorbable(st, u, 400)
        except Budget: a = 'store'
        c = C.cert(u, dep)
        print('L%d live=%d absorbable=%s cert=%s' % (l + 1, counts(st, u)[1], a, c))
