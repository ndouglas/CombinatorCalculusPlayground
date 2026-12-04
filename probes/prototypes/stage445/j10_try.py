import sys, json
from j10_lib import *
from j10_run import same_ctx
from j10_an2 import analyse2
t, pos, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
st, o = trace_nodes(t, pos, L)
with D._deep():
    a = analyse2(st, o['U'], same_ctx)
print(o['outcome'], o['why'], o['levels'])
print({k: v for k, v in a.items() if k != 'per'})
for x in a['per']: print(x)
