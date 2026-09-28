# Stage 404a: THE ROAD TO THE GROWTH PHASE — the entry, the descent law and the U_m opening, exact, plus
# the tail-consumption bound B(m).
# NC (Stage 400): atoms n ↔ N_n = (C C)^n S; (n+1) x y → x y n (1 NC step = 2 {S,C} head steps),
# 0 x y z → x z (y z) (1 NC step = 1 {S,C} head step). T lemma (Stage 402a, by hand): p q s R ⟶* 0 u v R,
# (u, v) = T(p, q, s); when s < p and s < q (third case) it takes exactly 3s + 2 rotations and gives
# (p − s − 1, q − s − 1).
#
# THE SLICE ABOVE THE DIAGONAL. d ≥ 1, e = d − 1, m = a − d − 1 ≥ 1 (so a − 1 = d + m, a − 2 = e + m):
#  (E) THE ENTRY, 3e + 11 NC steps:
#        0 a 1 0 d → a 0 (1 0) d → 0 (1 0) (a−1) d → 1 0 d X → 0 d 0 X → d X (0 X) → (a−1) d (0 X) e
#        → d (0 X) (a−2) e → 0 X (a−2) e e → (a−1) d e ((a−2) e) e            [X = (a−1) d; 9 steps]
#        ⟶^{3e+2} 0 m 0 ((e+m) e) e                  (T(d+m, e+1, e): third case, s = e)
#  (D) THE DESCENT, for y ≥ 1, m ≥ 1, ANY tail R (only the first four arguments are touched), 3y + 4 steps:
#        0 m 0 P R → m P (0 P) R → P (0 P) (m−1) R → y (0 P) (y+m−1) (m−1) R      [P = (y+m) y]
#        → 0 P (y+m−1) (y−1) (m−1) R → (y+m) y (y−1) Q (m−1) R                  [Q = (y−1+m) (y−1)]
#        ⟶^{3y−1} 0 m 0 Q (m−1) R                    (T(y+m, y, y−1): third case, s = y − 1)
#      Iterated from y = e with R = e: after the entry and e descent stages,
#        0 a 1 0 d ⟶^{(3e² + 17e + 22)/2} G(m, e) := 0 m 0 (m 0) (m−1)^e e.
#  (U) THE U_m OPENING. Write U_m := 0 m 0 (m 0) (= S N_m S (N_m S)), n = m − 1 ≥ 1, W = n (n n), W' = n W:
#        0 m 0 (m 0) R → m (m 0) (0 (m 0)) R → m 0 (0 (m 0)) n R → 0 (0 (m 0)) n n R → 0 (m 0) n (n n) R
#        → m 0 (n n) (n (n n)) R → 0 (n n) n W R → n n W W' R → n W (n−1) W' R → W (n−1) (n−1) W' R
#        → n n (n−1) (n−1) (n−1) W' R ⟶^{3n−1} 0 0 0 (n−1) (n−1) W' R      (T(n, n, n−1) = (0, 0))
#      i.e. U_m R ⟶^{3m+6} 0 0 0 c c W'_c R with c = m − 2, W'_c = N_{c+1} (N_{c+1} (N_{c+1} N_{c+1})),
#      valid for m ≥ 2, any tail R: NONE of the tail is read. After it comes the F-orbit of (0, 0, c, c)
#      (Stage 400 F lemma) and a phase-2 style cascade with W' as an extra argument (stage404_tailfree).
# CHECKED HERE (exact raw NC simulation, no accelerations):
#  part 1: (E)+(D): for every 2 ≤ d ≤ Dmax, d + 2 ≤ a ≤ Amax, the run of 0 a 1 0 d passes through
#          0 m 0 ((y+m) y) (m−1)^{e−y} e for y = e, e−1, …, 0 at exactly the predicted step counts
#          (3e + 11, then + (3y + 4) per stage), ending at G(m, e).
#  part 2: (U) for 2 ≤ m ≤ Mu: U_m reaches 0 0 0 (m−2) (m−2) W' at step 3m + 6 (m ≥ 3; for m = 2, c = 0 and
#          the state is 0 0 0 0 0 W'), with an EMPTY tail (the simulator gets stuck if a missing argument
#          were needed).
#  part 3: B(m), 1 ≤ m ≤ 30: from G(m, E) (E = 100), how many of the tail items (m−1)^E e the head ever
#          consumes within Nb raw NC steps. (Empirical; the certificates of stage404_tailfree PROVE
#          B(m) = 0 for 4 ≤ m ≤ M and the listed B for m ≤ 3.)
# Usage: python3 probes/stage404_descent.py [Dmax=80] [Amax=160] [Mu=2000] [Nb=300000]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from stage402_lib import atom, mk

Dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 80
Amax = int(sys.argv[2]) if len(sys.argv) > 2 else 160
Mu = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
Nb = int(sys.argv[4]) if len(sys.argv) > 4 else 300000

def raw(items):
    s = L.Sim(0, 0, 0, jump=False); s.h = 0; s.stk = list(reversed(items)); return s
def descent_state(m, y, e):
    return mk(0, (atom(m), atom(0), mk(y + m, (atom(y),))) + (atom(m - 1),) * (e - y) + (atom(e),))

# ---- part 1 ----
bad = 0; npts = 0; maxsteps = 0
for d in range(2, Dmax + 1):
    e = d - 1
    for a in range(d + 2, Amax + 1):
        m = a - d - 1; npts += 1
        s = raw([atom(a), atom(1), atom(0), atom(d)])
        checkpoints = {}; t = 3 * e + 11
        for y in range(e, -1, -1):
            checkpoints[t] = descent_state(m, y, e)
            t += 3 * y + 4
        last = max(checkpoints); assert last == (3 * e * e + 17 * e + 22) // 2
        ok = True
        while s.n <= last:
            if s.n in checkpoints and s.term() != checkpoints[s.n]: ok = False; break
            if s.step() is None: ok = False; break
        maxsteps = max(maxsteps, last)
        if not ok:
            bad += 1; print("MISMATCH", a, d, s.n, L.shw(s.term(), 40))
print(f"part 1: entry + descent law checked at {npts} points (2 ≤ d ≤ {Dmax}, d+2 ≤ a ≤ {Amax}); "
      f"mismatches {bad}; longest road {maxsteps} NC steps")

# ---- part 2 ----
bad = 0
for m in range(2, Mu + 1):
    n = m - 1; c = m - 2
    W = mk(n, (mk(n, (atom(n),)),)); W1 = mk(n, (W,))
    target = mk(0, (atom(0), atom(0), atom(c), atom(c), W1))
    s = raw([atom(m), atom(0), mk(m, (atom(0),))])
    while s.n < 3 * m + 6:
        if s.step() is None: break
    if s.n != 3 * m + 6 or s.term() != target:
        bad += 1; print("U-MISMATCH", m, s.n, L.shw(s.term(), 40))
print(f"part 2: U_m ⟶^(3m+6) 0 0 0 (m−2) (m−2) W' with empty tail, 2 ≤ m ≤ {Mu}: mismatches {bad}")

# ---- part 3 ----
E = 100
print(f"part 3: tail items of G(m, {E}) consumed within {Nb} raw NC steps (B(m), empirical):")
row = []
for m in range(1, 31):
    items = [atom(m), atom(0), mk(m, (atom(0),))] + [atom(m - 1)] * E + [atom(E)]
    s = raw(items); L0 = len(s.stk); low = L0; last_new = 0
    for i in range(Nb):
        Lb = len(s.stk); p = s.step()
        if p is None: break
        if Lb - p < low: low = Lb - p; last_new = s.n
    consumed_tail = max(0, (L0 - low) - 3)       # the first S step always pops the 3 head items
    row.append((m, consumed_tail, last_new))
print("   " + ", ".join(f"B({m})={b}" + (f"@{t}" if b else "") for m, b, t in row))
print("   (value@step = the raw NC step at which the deepest tail item was first consumed)")
