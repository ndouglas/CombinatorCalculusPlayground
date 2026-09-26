# Stage 402a: PHASE 2 DECODED (as far as it goes) — the F lemma by hand, the endings, the cascade,
# and one attractor family (THE J-CHAIN) proved by hand.
#  (1) THE F LEMMA, BY HAND. In NC ((n+1) x y → x y n, 0 x y z → x z (y z)); primes are "minus one".
#      T-rotation: p q s R → q s p' R (p ≥ 1). Three rotations lower the whole triple by one, so the
#      first head 0 appears after 3·min rotations (+1 or +2 when the minimum is not in front):
#      p q s R ⟶* 0 u v R with (u, v) = T(p, q, s) (ties go to the front). Then, for c ≥ 1:
#        a,b ≥ 1:  0 a b c d → a c (b c) d → c (b c) a' d → b c a' c' d → c a' b' c' d → a' b' c' c' d
#                  ⟶* 0 T(a',b',c') c' d
#        a = 0, b ≥ 1, d ≥ 1:  0 0 b c d → 0 c (b c) d → c d (b c d) → d (b c d) c' → b c d c' d'
#                  → c d b' c' d' → d b' c' c' d' → b' c' d' c' d' ⟶* 0 T(b',c',d') c' d'
#        a = b = 0, d ≥ 1:  0 0 0 c d → 0 c (0 c) d → c d (0 c d) → d (0 c d) c' → 0 c d c' d'
#        a ≥ 1, b = 0:  0 a 0 c d → a c (0 c) d → c (0 c) a' d → 0 c a' c' d
#      Every step is a head step on the first four arguments only, so it holds under any tail R.
#      (a = 0, d = 0 is the one excluded corner.) Part 1 re-checks F and T against raw NC. Both are
#      used as accelerations (stage402_lib.Sim, jump=True): F on head-0 states with four numeral
#      arguments on top, T on numeral heads whose first two arguments are numerals.
#  (2) THE ENTRY: w_k (S (C S C)) S ⟶¹³ S N_{k−1} N_{k−2} N_{k−2} N_{k−3} as {S,C} terms (LO steps).
#  (3) THE ENDINGS for k ≤ K: the phase-2 starts 0 a b 0 d with a, b ≥ 1.
#  (4) THE CASCADE: phase 2 is not one process. Head reduction of 0 a b 0 d relaunches F-orbits
#      (head-0 states with four numeral arguments on top, now with a growing tail of compound
#      arguments), each with smaller numerals, until the numerals are small and a periodic
#      "attractor" macro-cycle with growing compound items takes over. Printed for k = 34.
#  (5) THE J-CHAIN (k = 10, start 0 1 1 0 4), a hand-proved attractor. With
#        J = 0 G 0,  G = 1 (1 1) 0,  X2 = 0 (0 0) (0 J 0),  X3 = 0 X2,  X4 = 0 0 X3 (0 X3),  B = 0 X2 (0 X3),
#        X_{i+1} = 0 X_i (B (0 X_i))   (i ≥ 4),
#      for every i ≥ 5 and every tail R (c := 0 X_i, E_j := B (0 X_j)):
#        0 J 0 X_i R ⟶⁷ 0 X_i (0 0 X_i) c c R                    (J, G, 1 1 unwind: fixed steps)
#                    ⟶^{i−4} 0 X_4 E_4 c (E_5 c) … (E_{i−1} c) (0 0 X_i c) c R
#                        (descent: 0 X_{j+1} y c W → X_{j+1} c (y c) W = 0 X_j E_j c (y c) W)
#                    ⟶⁸ 0 J 0 (c (B c)) Q R = 0 J 0 X_{i+1} Q R       (X4, X3, X2 unwind)
#      so the head reduction is infinite: i + 11 steps per cycle, i → i + 1 forever. Part 5 checks
#      the law by simulation for i = 5 … 80 (exact items, tail never read).
#  (7) J-CHAIN COVERAGE: how many endings reach 0 J 0 X_i (i ≥ 5) — certified by (5) alone.
#  (8) HALTING PHASE-2 STARTS ARE NOT RARE (see stage402_phase2_grid): two infinite families, by hand.
#        d = 0:  0 a b 0 0 → a 0 (b 0) 0 → 0 (b 0) a' 0 → b 0 0 (a' 0) → 0 0 b' (a' 0) → 0 (a' 0) (b' (a' 0)),
#                a head normal form with normal arguments (NC size 6).
#        a = d+1, b = 1 (d ≥ 2), with e = d−1, X = e e:
#                0 (d+1) 1 0 d ⟶³ 1 0 d (d d) → 0 d 0 (d d) → d (d d) (0 (d d)) → d d (0 (d d)) e
#                → d (0 (d d)) e e → 0 (d d) e e e → d d e X e → d e e X e → e e e X e
#                ⟶* 0 0 0 X e  (T(e,e,e) = (0,0)) → 0 X (0 X) e → X e (0 X e) = e e e W  (W = 0 X e)
#                ⟶* 0 0 0 W → 0 W (0 W): normal, NC size 10.
#  (6) THE EXCEPTIONS k = 4, 6, 15: their phase-2 head reductions get stuck (a head normal form),
#      and the arguments normalize.
# Usage: python3 probes/stage402_phase2_decode.py [K=2000]
import sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage402_lib as L
from stage402_lib import atom, mk, app, H, A, SZ, shw

K = int(sys.argv[1]) if len(sys.argv) > 1 else 2000

# ---- part 1: the F lemma against raw NC ----
def nc_first_return(a, b, c, d, maxsteps=200000):
    s = L.Sim(a, b, d, jump=False, c=c)
    for _ in range(maxsteps):
        if s.step() is None: return None
        if s.h == 0 and len(s.stk) == 4 and all(not A[x] for x in s.stk):
            return tuple(H[x] for x in reversed(s.stk))
    return None
ok = bad = skip = 0; M = 20
for a in range(M):
    for b in range(M):
        for c in range(1, M):
            for d in range(M):
                if a == 0 and d == 0: skip += 1; continue
                r = nc_first_return(a, b, c, d)
                if r == L.F(a, b, c, d): ok += 1
                else: bad += 1
print(f"== part 1: F lemma vs raw NC, a,b,d < {M}, 1 ≤ c < {M} (a = d = 0 excluded: {skip}): agree {ok}, disagree {bad}")
okT = badT = 0
for p in range(1, 40):
    for q in range(40):
        for r in range(40):
            s = L.Sim(0, 0, 0, jump=False); s.h = p; s.stk = [atom(99), atom(r), atom(q)]   # tail item 99
            while s.h != 0: s.step()
            got = (H[s.stk[-1]], H[s.stk[-2]]) if len(s.stk) == 3 and H[s.stk[-3]] == 99 else None
            if got == L.T(p, q, r): okT += 1
            else: badT += 1
print(f"   T lemma (p q s R ⟶* 0 T(p,q,s) R, rotations only) vs raw NC, 1 ≤ p < 40, q, s < 40: agree {okT}, disagree {badT}")

# ---- part 2: the 13-step entry ----
def w_term(k):
    return ((L.sc_numeral(k), ('S', (('C', 'S'), 'C'))), 'S')
bad2 = []
for k in range(3, K + 1):
    t = w_term(k)
    for _ in range(13): t = L.sc_lo_step(t)
    target = L.sc_of_nc(mk(0, (atom(k - 1), atom(k - 2), atom(k - 2), atom(k - 3))))
    if t != target: bad2.append(k)
print(f"== part 2: w_k (S (C S C)) S ⟶¹³ S N_(k−1) N_(k−2) N_(k−2) N_(k−3) for 3 ≤ k ≤ {K}: "
      f"{'all equal' if not bad2 else 'MISMATCH ' + str(bad2[:10])}")

# ---- part 3: endings ----
E = L.phase2_endings(K)
allend = [(k,) + L.ending(k) for k in range(3, K + 1)]
halt_side = [e for e in allend if e[1] * e[2] == 0]
print(f"== part 3: k = 3..{K}: orbit endings with a·b = 0: {len(halt_side)};  with a, b ≥ 1 (phase 2): {len(E)}")
print("   first phase-2 starts (k, a, b, d):", E[:24])
print("   relations over the phase-2 starts: a − d ∈", (min(e[1] - e[3] for e in E), max(e[1] - e[3] for e in E)),
      " b − d ∈", (min(e[2] - e[3] for e in E), max(e[2] - e[3] for e in E)),
      " d = 0 only for k =", [e[0] for e in E if e[3] == 0],
      " a = 1:", sum(1 for e in E if e[1] == 1), " b = 1:", sum(1 for e in E if e[2] == 1))

# ---- part 4: the cascade for k = 34 ----
def cascade(a, b, d, nsteps, maxprint):
    s = L.Sim(a, b, d, jump=False); prev = None; lines = 0
    names = {}
    def nm(x):
        if not A[x]: return str(H[x])
        if SZ[x] <= 7: return shw(x)
        if x not in names: names[x] = "t%d[%d]" % (len(names), SZ[x])
        return names[x]
    while s.n < nsteps and lines < maxprint:
        stk = s.stk
        if s.h == 0 and len(stk) >= 4 and all(not A[x] for x in stk[-4:]):
            q = tuple(H[x] for x in stk[-1:-5:-1])
            if prev is None or q[2] != prev[2] - 1 or q[2] == 0:
                tag = "ENDING" if q[2] == 0 else "launch"
                print(f"   step {s.n:6d} {tag:6s} 0 {q[0]} {q[1]} {q[2]} {q[3]} | tail:",
                      " ".join(nm(x) for x in stk[-5:-11:-1]), f"(stack {len(stk)})")
                lines += 1
            prev = q
        elif s.h == 0 and len(stk) >= 4: prev = None
        if s.step() is None: print("   head stuck at", s.n); break
print("== part 4: the phase-2 cascade for k = 34 (start 0 20 11 0 23): maximal F-runs, raw NC head reduction")
cascade(20, 11, 23, 3000, 70)

# ---- part 5: the J-chain law ----
Z = atom(0)
G = mk(1, (mk(1, (atom(1),)), Z)); J = mk(0, (G, Z))
X = {2: mk(0, (mk(0, (Z,)), mk(0, (J, Z))))}
X[3] = mk(0, (X[2],)); X[4] = mk(0, (Z, X[3], mk(0, (X[3],))))
B = mk(0, (X[2], mk(0, (X[3],))))
for i in range(5, 200): X[i] = mk(0, (X[i - 1], app(B, mk(0, (X[i - 1],)))))
XI = {v: k for k, v in X.items()}
# (a) the k = 10 run enters the chain
s = L.Sim(1, 1, 4, jump=False); first = None
while s.n < 5000:
    if s.h == 0 and len(s.stk) >= 3 and s.stk[-1] == J and s.stk[-2] == Z and XI.get(s.stk[-3], 0) >= 5:
        first = (s.n, XI[s.stk[-3]]); break
    s.step()
print(f"== part 5: the J-chain. k = 10 reaches 0 J 0 X_{first[1]} at head step {first[0]}")
# (b) the law, from the bare state 0 J 0 X_i with a symbolic-free empty tail: count steps, low-water
lawok = 0; lawbad = []
for i in range(5, 81):
    s = L.Sim(0, 0, 0, jump=False); s.h = 0; s.stk = [X[i], Z, J]; L0 = 3; low = 3; n = 0; hit = None
    while n < 10 * i + 100:
        Lb = len(s.stk); p = s.step(); n += 1
        if p is None: break
        low = min(low, Lb - p)
        if s.h == 0 and len(s.stk) >= 3 and s.stk[-1] == J and s.stk[-2] == Z:
            hit = (n, s.stk[-3]); break
    if hit and hit[0] == i + 11 and hit[1] == X[i + 1] and low >= 0: lawok += 1
    else: lawbad.append((i, hit[0] if hit else None))
print(f"   law 0 J 0 X_i ⟶^(i+11) 0 J 0 X_(i+1) Q (tail never read) holds for i = 5..80: {lawok}/76", lawbad[:5])

# ---- part 6: the exceptions ----
for k in (4, 6, 15):
    a, b, c, d = L.ending(k)
    s = L.Sim(a, b, d, jump=False)
    while s.step() is not None: pass
    f = L.phase2_fate(a, b, d, 200000)
    print(f"== part 6: k = {k}: start 0 {a} {b} 0 {d}; head stuck after {s.n} steps at "
          f"{shw(s.term(), 40)}; full normal form (NC size {f[1]}): {shw(f[2], 40)}")

# ---- part 7: how many phase-2 endings reach the (hand-proved) J-chain ----
def reaches_jchain(a, b, d, N):
    s = L.Sim(a, b, d)
    while s.n < N:
        st = s.stk
        if s.h == 0 and len(st) >= 3 and st[-1] == J and st[-2] == Z and XI.get(st[-3], 0) >= 5: return True
        if s.step() is None: return False
    return False
import threading
def part7():
    hits = [k for k, a, b, d in E if reaches_jchain(a, b, d, 400000)]
    print(f"== part 7: phase-2 endings k ≤ {K} whose (F/T-accelerated) head run reaches 0 J 0 X_i (i ≥ 5) within 4e5 "
          f"macro steps: {len(hits)} of {len(E)} — divergence by the hand-proved J-chain law alone; the first: {hits[:20]}")
threading.stack_size(1 << 29); th = threading.Thread(target=part7); th.start(); th.join()

# ---- part 8: two infinite families of HALTING phase-2 starts (hand proofs in the header) ----
bad8 = [d for d in range(2, K + 1) if L.phase2_fate(d + 1, 1, d, 20 * d + 100)[:2] != ("HALT", 10)]
bad0 = [(a, b) for a in range(1, 30) for b in range(1, 30) if L.phase2_fate(a, b, 0, 1000)[:2] != ("HALT", 6)]
print(f"== part 8: 0 (d+1) 1 0 d halts with an NC normal form of size 10 for 2 ≤ d ≤ {K}: "
      f"{'all' if not bad8 else 'EXCEPT ' + str(bad8[:10])};  0 a b 0 0 halts (size 6) for 1 ≤ a, b < 30: {'all' if not bad0 else bad0[:10]}")
