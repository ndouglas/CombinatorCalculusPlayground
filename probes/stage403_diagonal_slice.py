# Stage 403: THE DIAGONAL SLICE. Fates of the NC states 0 a 1 0 d = S N_a N_1 S N_d ({S,C}: N_j = (C C)^j S)
# for 2 ≤ d ≤ D, 0 ≤ a ≤ A. H = the leftmost-outermost normalizer reaches a normal form (stage402_lib,
# fuel 20000, exact); N = divergence certified by a regular recurrence set (stage402_lib.certify); ? = neither.
# The point: if {S,C} weak normalization were a regular tree language, the set of (a, d) with
# S N_a N_1 S N_d normalizing would be a finite union of rectangles (a deterministic tree automaton sees
# N_a and N_d only through their states). The diagonal a = d + 1 halts while every point above it is
# certified divergent — the classical non-recognizable pattern (pigeonhole on the states of N_d, N_{d+1}).
# Usage: python3 probes/stage403_diagonal_slice.py [D=40] [A=70]    (≈ 13 min on 8 workers)
# the b = 1 slice: fates of NC 0 a 1 0 d  (= S N_a N_1 S N_d) for 2 <= d <= D, 0 <= a <= A
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from multiprocessing import Pool
D=int(sys.argv[1]) if len(sys.argv)>1 else 40; A=int(sys.argv[2]) if len(sys.argv)>2 else 70
def cls(p):
    a,d=p
    f=L.phase2_fate(a,1,d,20000)
    if f[0]=='HALT': return (a,d,'H')
    for N0,W in [(100000,20000),(400000,40000)]:
        r=L.certify(a,1,d,N0,W)
        if isinstance(r,dict): return (a,d,'N')
    return (a,d,'?')
if __name__=='__main__':
    pts=[(a,d) for d in range(2,D+1) for a in range(0,A+1)]
    with Pool(8) as P: res=P.map(cls,pts,chunksize=4)
    g={(a,d):f for a,d,f in res}
    for d in range(2,D+1):
        print('%3d '%d + ''.join(g[(a,d)] for a in range(A+1)))
    above=[(a,d,g[(a,d)]) for (a,d) in g if a>d+1 and g[(a,d)]!='N']
    print('a > d+1 not certified-divergent:', above[:40], len(above))
