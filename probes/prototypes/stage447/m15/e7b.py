# E7b: by Proposition 3, (F(2n,n), F(n,n)) reduces to (F(n,n), F(0,n)) after n hnf layers; size curve of that base certificate.
# Also verify the 4-step identity F(j,b) ->5 Phi(F(j-1,b)) numerically (head reduction).
import hsep as H
from lib import *
from sep import ladder
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F = lambda j, b: ap(tower(j, c), tower(b + 1, c), 'S')
ok = True
for j in range(1, 8):
    for b in range(0, 6):
        t = F(j, b)
        for _ in range(4): t = head_step(t)
        phi = ap(S, F(j - 1, b), ap(tower(b, c), S, F(j - 1, b)))
        ok &= (t == phi)
print('4-step identity j<8,b<6:', ok, flush=True)
for n in []:
    sep._tab.clear(); t0 = time.time()
    v, lev, log = ladder(F(n, n), F(0, n), maxst=6000, tmax=60, levels=['K3Wall'])
    st = [x for x in log if x[0] == lev][0][2:4] if lev else log
    print('F(n,n) vs F(0,n)', n, v, lev, st, f'{time.time()-t0:.1f}s', flush=True)
