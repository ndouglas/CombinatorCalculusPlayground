import sys, time
from sep import *
T1 = parse('S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))')
T2 = parse('S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))')
t0 = time.time()
print(ladder(T1, T2, maxst=3000, tmax=300), f'{time.time()-t0:.1f}s')
