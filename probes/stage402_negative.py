# Stage 402d: the two certificate routes that did NOT work, recorded exactly.
#  (b) SUBTERM LOOPS s ⟶⁺ C[s]. Over the first TR head steps of the phase-2 run of k (default
#      k = 10, start 0 1 1 0 4), every subterm of every reduct with ≤ LMAX NC nodes that is not a
#      normal form is reduced leftmost-outermost for ≤ M steps, checking after each step whether it
#      contains itself. Also printed: how many spine arguments are normal forms (k = 34: most are;
#      k = 10: most are NOT — they contain X4 = 0 0 X3 (0 X3), a redex — but they are large and are
#      consumed by the head, which is where the divergence is). Reading: no small argument-level loop
#      shows up; what is certified instead is HEAD divergence, by recurrence sets of spine states
#      (stage402_certify.py).
#  (c-automata) Endrullis–Zantema NFA certificates by SAT: see stage402_ez_sat.py (needs python-sat).
# Usage: python3 probes/stage402_negative.py [k=10] [TR=1500] [LMAX=60] [M=1000]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from stage402_lib import mk, atom, app, H, A, SZ

k = int(sys.argv[1]) if len(sys.argv) > 1 else 10
TR = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
LMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 60
M = int(sys.argv[4]) if len(sys.argv) > 4 else 1000
NFM = {}
def isnf(t):
    r = NFM.get(t)
    if r is None:
        h, a = H[t], A[t]
        r = not ((h > 0 and len(a) >= 2) or (h == 0 and len(a) >= 3)) and all(isnf(x) for x in a)
        NFM[t] = r
    return r
def lostep(t):
    h, a = H[t], A[t]
    if h > 0 and len(a) >= 2: x, y = a[0], a[1]; return mk(H[x], A[x] + (y, atom(h - 1)) + a[2:])
    if h == 0 and len(a) >= 3: x, y, z = a[0], a[1], a[2]; return mk(H[x], A[x] + (z, app(y, z)) + a[3:])
    for i, x in enumerate(a):
        if not isnf(x): return mk(h, a[:i] + (lostep(x),) + a[i + 1:])
    return None
def contains(t, s):
    ss = SZ[s]; st = [t]; seen = set()
    while st:
        x = st.pop()
        if x == s: return True
        if x in seen or SZ[x] <= ss: continue
        seen.add(x); st.extend(A[x])
    return False
_, a, b, _, d = (k,) + L.ending(k)
s = L.Sim(a, b, d, jump=False)
tested = set(); found = []; nf_args = tot_args = 0
for n in range(TR):
    for x in s.stk:
        tot_args += 1; nf_args += isnf(x)
    st = list(s.stk); seen = set()
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st.extend(A[x])
        if x in tested or SZ[x] > LMAX or isnf(x): continue
        tested.add(x); u = x
        for m in range(M):
            u = lostep(u)
            if u is None or SZ[u] > 20000: break
            if contains(u, x): found.append((n, m + 1, L.shw(x, 40))); break
    if s.step() is None: break
print(f"== (b) k = {k}, start 0 {a} {b} 0 {d}: {TR} head steps; non-normal subterms ≤ {LMAX} nodes tested: {len(tested)}; "
      f"loops s ⟶⁺ C[s] within {M} LO steps: {len(found)}", found[:5])
print(f"   spine arguments that are normal forms: {nf_args}/{tot_args} (summed over the {TR} states)")
