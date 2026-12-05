# E7e: frontier map of direct separation for (F(k,b), F(0,b)), k = 1..8, b = 0..4.
from lib import *
from sep import ladder
c = parse('S (S S) (S S)')
def tower(n, x):
    for _ in range(n): x = ap(S, S, x)
    return x
F = lambda j, b: ap(tower(j, c), tower(b + 1, c), 'S')
for b in range(0, 5):
    row = []
    for k in range(1, 9):
        sep._tab.clear()
        v, lev, log = gladder(F(k, b), F(0, b), hs=(0, 1), tmax=5)
        if v != 'SEP':
            v, lev, log = ladder(F(k, b), F(0, b), maxst=4000, tmax=10, levels=['K2Wall', 'K3Wall', 'K3W', 'K4W'])
        st = [x for x in log if x[0] == lev][0][2] if lev else '-'
        row.append(f'k={k}:{lev or "FAIL"}/{st}')
    print('b=%d' % b, ' '.join(row), flush=True)
