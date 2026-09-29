# Stage 407b: P, Q FOR THE SLOPE-2 ROUTER. With the router X = C (C (S (C C)) (C C)) S
# (stage407_router_search: X (S X) z n r1 r2 ⟶^26 n z z r1 r2, symbolic), the family
#     W(a, d) = N_d N_a N_d X N_d P Q
# runs (a = 2d + 1 + y, i.e. z = a − d − 1, e = d):  ⟶ N_e N_z N_z P Q and the triple countdown T(e, z, z) gives
#     z = e       : S S S P Q            → P Q (S P Q)                           (want: HALT)
#     z = e + y   : S N_y N_y P Q        → P (N_y P) N_{y−1} Q      (y ≥ 1)       (want: DIVERGE)
#     z = e − 1 − w: S S N_w P Q         → P Q (N_w P Q)            (w ≥ 0)       (w = 0 is the tie again!)
# so the w = 0 row (z = e − 1, a = 2d) necessarily behaves as the tie; the best possible is the pair of lines
# a ∈ {2d, 2d + 1}. Conditions searched (closed normal P ≤ MAXP, Q ≤ MAXQ leaves):
#   (A) P Q (S P Q) has a normal form;  (B) P (N_y P) N_{y−1} Q diverges (certified) for y = 1..Y;
#   (C) P Q (N_w P Q) diverges (certified) for w = 1..Y.
# (The Stage 405 P, Q satisfy (A) and (B) but NOT (C) — P Q (N_w P Q) halts — which is why they give the
#  ≤-tester W_le of stage407_slope2.py, halting on d + 1 ≤ a ≤ 2d + 1.)  Result at P ≤ 5, Q ≤ 4: no pair.
# Usage: python3 probes/stage407_pq2_search.py 5 4 6 [fuel=3000]
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *
MAXP, MAXQ, Y = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
FUEL = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
hp = Heap()
def T(t): return build(hp, t, {})
def tb(*xs):
    r = xs[0]
    for x in xs[1:]: r = hp.app(r, x)
    return r
Ps = [p for m in range(1, MAXP + 1) for p in closed_normal(m)]
Qs = [q for m in range(1, MAXQ + 1) for q in closed_normal(m)]
found = []; t0 = time.time(); n = 0
for P in Ps:
    p = T(P)
    for Q in Qs:
        q = T(Q); n += 1
        if len(hp.L) > 2000000: hp = Heap(); p = T(P); q = T(Q)
        f, _ = normalize(hp, tb(p, q, tb(S, p, q)), FUEL, 10 * FUEL)
        if f != 'H': continue
        ok = True
        for y in range(1, Y + 1):
            f, _ = normalize(hp, tb(p, hp.app(hp.num(y), p), hp.num(y - 1), q), FUEL, 10 * FUEL)
            if f != 'N': ok = False; break
            f, _ = normalize(hp, tb(p, q, tb(hp.num(y), p, q)), FUEL, 10 * FUEL)
            if f != 'N': ok = False; break
        if ok:
            found.append((leaves(P) + leaves(Q), render(P), render(Q)))
print(f"pairs {n}  (P ≤ {MAXP}, Q ≤ {MAXQ}, y, w ≤ {Y})  hits {len(found)}  time {time.time()-t0:.0f}s")
for x in sorted(found)[:30]: print(f"   P = {x[1]}   Q = {x[2]}   |P|+|Q| = {x[0]}")
