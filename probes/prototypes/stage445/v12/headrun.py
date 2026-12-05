from sk2 import *
import sys
# head-reduce t1, t2 (real twins) and C[Y] with delta; report spine lengths
for name, t, hs in (('t1', T1, head_step), ('t2', T2, head_step), ('CY', CY, head_stepD)):
    spl = []
    for i in range(3000):
        n = hs(t)
        if n is None: print(name, 'hnf at', i, show(t)[:200]); break
        t = n
        if size(t) > 200000: print(name, 'size cap at', i); break
        h, args = spine(t); spl.append(len(args))
    print(name, 'steps', i, 'size', size(t), 'spine samples', spl[:40], spl[-10:], 'min spine after 100', min(spl[100:]) if len(spl)>100 else None)
