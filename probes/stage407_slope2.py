# Stage 407b: SLOPE-2 AND SUM TESTERS, end to end. Designed from the Stage 405 tester by a SECOND triple countdown
# behind the first (routers from stage407_router_search.py; P = S C C (C S C), Q = C (C C S) as in Stage 405).
#   The first countdown: N_d N_a N_d X T ⟶^{6d} S N_x S X T (x = a − d ≥ 0; sc_triple_first), and for x ≥ 1
#   S N_x S X T ⟶ N_x X (S X) T ⟶² X (S X) N_{x−1} T. A router X re-enters a triple on z = N_{x−1}:
#     Xnzz = C (C (S (C C)) (C C)) S   X (S X) z n r…   ⟶^26 n z z r…          (8 leaves)
#     Xzmn = C (C C C) (C S C)         X (S X) z n m r… ⟶^18 z m n r…          (7 leaves)
#     Xnmz = C (C C C) C               X (S X) z n m r… ⟶^12 n m z r…          (5 leaves)
#   and the second countdown with the Stage 405 tail P Q decides a comparison of z = a − d − 1 with the new numeral.
# Families (holes A, D, E ↦ N_a, N_d, N_e; the prediction is claimed on the half-space a ≥ d only):
#   W_le  = N_d N_a N_d Xnzz N_d P Q            predicted H ⇔ d + 1 ≤ a ≤ 2d + 1
#   W_ge  = N_d N_a N_d Xzmn N_d N_d P Q        predicted H ⇔ a ≥ 2d + 1
#   W_ge0 = N_d N_a N_d Xnmz N_d N_d P Q        predicted H ⇔ a ≥ 2d
#   W_eq  = S W_le W_ge                         predicted H ⇔ a = 2d + 1  (S with two arguments is head-normal, so
#                                               WN(S u v) ⇔ WN(u) ∧ WN(v): intersection)
#   V_le  = N_d N_a N_d Xnzz N_e P Q            predicted H ⇔ d + 1 ≤ a ≤ d + e + 1
#   V_ge  = N_d N_a N_d Xzmn N_e N_e P Q        predicted H ⇔ a ≥ d + e + 1
#   V_eq  = S V_le V_ge                         predicted H ⇔ a = d + e + 1
# The CLAIM is on a ≥ d + 1 (the second countdown needs x = a − d ≥ 1); the diagonal a = d is reported separately.
# Fates: H normal form (fuel), N certified (subterm / head-prefix recurrence, stage407_lib), U unknown.
# Usage: python3 probes/stage407_slope2.py 30 70 [W_eq,V_eq,…]   (d ≤ 30, a ≤ 70; three-numeral families on d, e ≤ 12, a ≤ 30)
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *
D_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
A_MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 70
ONLY = sys.argv[3].split(',') if len(sys.argv) > 3 else None      # optional family filter, e.g. W_eq,V_eq
P = ((('S', 'C'), 'C'), (('C', 'S'), 'C')); Q = ('C', (('C', 'C'), 'S'))
Xnzz = (('C', (('C', ('S', ('C', 'C'))), ('C', 'C'))), 'S')
Xzmn = (('C', (('C', 'C'), 'C')), (('C', 'S'), 'C'))
Xnmz = (('C', (('C', 'C'), 'C')), 'C')
print('routers:', render(Xnzz), '|', render(Xzmn), '|', render(Xnmz))
W_le = from_spine(['D', 'A', 'D', Xnzz, 'D', P, Q])
W_ge = from_spine(['D', 'A', 'D', Xzmn, 'D', 'D', P, Q])
W_ge0 = from_spine(['D', 'A', 'D', Xnmz, 'D', 'D', P, Q])
W_eq = (('S', W_le), W_ge)
V_le = from_spine(['D', 'A', 'D', Xnzz, 'E', P, Q])
V_ge = from_spine(['D', 'A', 'D', Xzmn, 'E', 'E', P, Q])
V_eq = (('S', V_le), V_ge)
FAM2 = [('W_le', W_le, lambda a, d: d + 1 <= a <= 2 * d + 1),
        ('W_ge', W_ge, lambda a, d: a >= 2 * d + 1),
        ('W_ge0', W_ge0, lambda a, d: a >= 2 * d),
        ('W_eq', W_eq, lambda a, d: a == 2 * d + 1)]
FAM3 = [('V_le', V_le, lambda a, d, e: d + 1 <= a <= d + e + 1),
        ('V_ge', V_ge, lambda a, d, e: a >= d + e + 1),
        ('V_eq', V_eq, lambda a, d, e: a == d + e + 1)]
FUEL, CAP = 200000, 2000000
hp = [Heap()]
def fate(t, env):
    if len(hp[0].L) > 300000: hp[0] = Heap()
    return normalize(hp[0], build(hp[0], t, env), FUEL, CAP)[0]
t0 = time.time()
for name, t, pred in FAM2:
    if ONLY and name not in ONLY: continue
    print(f"\n== {name} = {render(t)}   ({leaves(t)} leaves)   grid d = 0..{D_MAX}, a = 0..{A_MAX}")
    bad = []; cnt = {'H': 0, 'N': 0, 'U': 0}; below = {'H': 0, 'N': 0, 'U': 0}
    for d in range(0, D_MAX + 1):
        row = ''
        for a in range(0, A_MAX + 1):
            f = fate(t, {'A': a, 'D': d}); row += f
            if a >= d:
                cnt[f] += 1
                if f == 'U' or (f == 'H') != pred(a, d): bad.append((a, d, f))
            else: below[f] += 1
        if d <= 14 or d % 5 == 0: print(f"  d={d:2d} {row}")
    print(f"  on a ≥ d: H {cnt['H']}  N {cnt['N']}  U {cnt['U']};  violations of the prediction (incl. U): {len(bad)} {bad[:12]}")
    off = [b for b in bad if b[0] > b[1]]
    print(f"  of which OFF the diagonal (a ≥ d + 1, the claimed region): {len(off)} {off[:12]};  on a = d: " +
          ' '.join(f"{b[2]}@{b[1]}" for b in bad if b[0] == b[1]))
    print(f"  below the diagonal (a < d, not claimed): H {below['H']}  N {below['N']}  U {below['U']}")
    print(f"  [{time.time()-t0:.0f}s]", flush=True)
E_MAX = 12; A3 = 30
for name, t, pred in FAM3:
    if ONLY and name not in ONLY: continue
    print(f"\n== {name} = {render(t)}   ({leaves(t)} leaves)   grid d, e = 0..{E_MAX}, a = 0..{A3}")
    bad = []; cnt = {'H': 0, 'N': 0, 'U': 0}
    for d in range(0, E_MAX + 1):
        for e in range(0, E_MAX + 1):
            row = ''
            for a in range(0, A3 + 1):
                f = fate(t, {'A': a, 'D': d, 'E': e}); row += f
                if a >= d:
                    cnt[f] += 1
                    if f == 'U' or (f == 'H') != pred(a, d, e): bad.append((a, d, e, f))
            if d in (3, 7) and e <= 8: print(f"  d={d:2d} e={e:2d} {row}")
    print(f"  on a ≥ d: H {cnt['H']}  N {cnt['N']}  U {cnt['U']};  violations of the prediction (incl. U): {len(bad)} {bad[:12]}")
    off = [b for b in bad if b[0] > b[1]]
    print(f"  of which OFF the diagonal (a ≥ d + 1, the claimed region): {len(off)} {off[:12]}")
    print(f"  [{time.time()-t0:.0f}s]", flush=True)
