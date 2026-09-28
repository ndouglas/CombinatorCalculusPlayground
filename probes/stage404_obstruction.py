# Stage 404d: WHY THE STRIP DOES NOT CLOSE — the growth phase of U_m runs the chaotic F-orbit of (0, 0, c, c).
# By stage404_descent (U), U_m R ⟶^{3m+6} 0 0 0 c c W'_c R (c = m − 2), and the Stage 400 F lemma then
# takes the head through the F-orbit of (0, 0, c, c) to its ending (a, b, 0, d) — the next phase is a
# phase-2 cascade from 0 a b 0 d W'_c. A parametric certificate (numerals c + const with case splits) would
# need the ending as a finite case analysis in c. This probe measures that it is not one:
#  part 1: for c in [lo, hi) and every modulus q ≤ Q, within each residue class c ≡ r (mod q) the ending
#          (a, b, d) and the orbit length are tested for affine behaviour on three consecutive class members;
#          prints the longest affine run found (a run of 1 = no three consecutive members affine).
#  part 2: how often the ending has a·b = 0 (in σ₁ that is the halting side; here the tail W' keeps the
#          run going, so it is not a fate criterion) — just the distribution.
#  part 3: the orbit length (number of F steps) is exactly c for every tested c (the clock).
# Speculation, not checked: the irregularity is the Stage 403 end-game (a triangular subtractive descent
# once the clock is below the other coordinates), the same obstruction as the one-parameter σ₁ slice.
# Usage: python3 probes/stage404_obstruction.py [lo=1000] [hi=3000] [Q=60]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
lo = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
hi = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
Q = int(sys.argv[3]) if len(sys.argv) > 3 else 60
E = {}
for c in range(lo, hi):
    q = (0, 0, c, c); n = 0
    while L.F_applies(q): q = L.F(*q); n += 1
    E[c] = (q[0], q[1], q[3], n)
best = (0, None)
for q in range(1, Q + 1):
    for r in range(q):
        cs = [c for c in range(lo, hi) if c % q == r]
        run = 1
        for i in range(2, len(cs)):
            x, y, z = E[cs[i - 2]], E[cs[i - 1]], E[cs[i]]
            if all(z[j] - y[j] == y[j] - x[j] for j in range(3)):
                run += 1
                if run > best[0]: best = (run, (q, r, cs[i]))
            else: run = 1
print(f"part 1: c in [{lo}, {hi}), moduli q ≤ {Q}: longest run of affine endings within a residue class = "
      f"{max(1, best[0])} {best[1] or ''}")
z = sum(1 for c in E if E[c][0] * E[c][1] == 0)
print(f"part 2: endings with a·b = 0: {z} of {len(E)}")
print(f"part 3: orbit length == c for all tested c: {all(E[c][3] == c for c in E)}")
print("   sample endings (a, b, d):", "  ".join(f"{c}:{E[c][0]},{E[c][1]},{E[c][2]}" for c in range(lo, lo + 12)))
