import sys, time
from sep import *
import sep
l = open(sys.argv[1]).readlines()[int(sys.argv[2])]
a, b, lab = [x.strip() for x in l.split('|')]
t1, t2 = parse(a), parse(b)
for lev in ['K1','K2','K3','K1W','K2W','K3W','K4W','K2Wall','K3Wall']:
    t0 = time.time()
    v = ladder(t1, t2, tmax=8, levels=[lev])
    print(lev, v[0], v[2], f'{time.time()-t0:.1f}s', flush=True)
