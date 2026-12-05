# k11_cert (latent rule, depth 6) + j10 targeted absorption on the root and the first 30 canonical nodes of #6321 LR
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
from k11_cert import Cert
import j10_absorb
from collections import Counter
st, o = trace_nodes(T6321, 'LR', 30, nodes=2_000_000)
C = Cert(st, o['y'], cands=6); res = Counter()
with D._deep():
    for u in o['U']:
        try: a = j10_absorb.absorbable(st, u, 400)
        except Budget: a = 'store'
        res[(C.cert(u, 6), a)] += 1
print('canonical nodes L1..L30: (cert depth 6, absorbable) ->', dict(res))
