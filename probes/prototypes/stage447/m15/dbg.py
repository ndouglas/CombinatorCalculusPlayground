import hsep as H
from lib import *
import time
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F=lambda j,b: ap(tower(j, c), tower(b + 1, c), 'S')
orig=H._hsep
def tr(t1,t2,d,*a):
    print('d',d, flush=True); return orig(t1,t2,d,*a)
H._hsep=tr
ob=H.base
def b2(t1,t2,tm):
    t0=time.time(); print('base start', flush=True); r=ob(t1,t2,tm); print('base',time.time()-t0,r,flush=True); return r
H.base=b2
oh=H.hnf
def h2(t, **k):
    t0=time.time(); r=oh(t, **k); print('hnf', r[1], time.time()-t0, flush=True); return r
H.hnf=h2
print(H.hsep(F(2,1),F(1,1),maxdepth=50,tmax=1,budget=20))
