# Stage 404c: THE DIAGONAL SLICE, EXTENDED BOX — an independent, direct re-check of C27' on
# 2 ≤ d ≤ D, 0 ≤ a ≤ A (default 80 × 160), not using the stage404 reduction.
# Fates of NC 0 a 1 0 d = S N_a N_1 S N_d exactly as in stage403_diagonal_slice.py:
#   H = the leftmost-outermost normalizer reaches a normal form (stage402_lib.phase2_fate, fuel 20000, exact);
#   N = divergence certified by a regular recurrence set found from the concrete start term
#       (stage402_lib.certify, tries (N0, W) = (2e3, 2e3), (2e4, 2e4), (1e5, 2e4), (4e5, 4e4); soundness as in
#       the stage402_lib header: an infinite head reduction, so no {S,C} normal form);
#   ? = neither.
# Usage: python3 probes/stage404_census.py [D=80] [A=160] [workers=4]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from multiprocessing import Pool
D = int(sys.argv[1]) if len(sys.argv) > 1 else 80
A = int(sys.argv[2]) if len(sys.argv) > 2 else 160
NW = int(sys.argv[3]) if len(sys.argv) > 3 else 4
def cls(p):
    a, d = p
    f = L.phase2_fate(a, 1, d, 20000)
    if f[0] == 'HALT': return (a, d, 'H')
    for N0, W in [(2000, 2000), (20000, 20000), (100000, 20000), (400000, 40000)]:
        r = L.certify(a, 1, d, N0, W)
        if isinstance(r, dict): return (a, d, 'N')
        if r[0] == "HEADSTUCK": break
    return (a, d, '?')
if __name__ == '__main__':
    pts = [(a, d) for d in range(2, D + 1) for a in range(0, A + 1)]
    with Pool(NW, maxtasksperchild=40) as P: res = P.map(cls, pts, chunksize=4)
    g = {(a, d): f for a, d, f in res}
    for d in range(2, D + 1):
        print('%3d ' % d + ''.join(g[(a, d)] for a in range(A + 1)))
    above = [(a, d, g[(a, d)]) for (a, d) in g if a > d + 1 and g[(a, d)] != 'N']
    diag = [(a, d, g[(a, d)]) for (a, d) in g if a == d + 1 and g[(a, d)] != 'H']
    halts_off = sorted((a, d) for (a, d) in g if g[(a, d)] == 'H' and a != 0 and a != d + 1)
    unres = sorted((a, d) for (a, d) in g if g[(a, d)] == '?')
    print(f'points {len(g)}; above the diagonal (a > d+1): {sum(1 for (a, d) in g if a > d + 1)}, '
          f'not certified divergent: {len(above)} {above[:40]}')
    print(f'diagonal a = d+1 not halting: {diag}')
    print(f'halting off {{a = 0}} ∪ diagonal: {halts_off}')
    print(f'unresolved (all below the diagonal?): {unres}')
