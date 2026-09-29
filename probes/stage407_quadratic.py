# Stage 407b: THE QUADRATIC (NON-SEMILINEAR) CANDIDATES — census-found, 10 leaves counting each numeral as one:
#   Q0 = N_d N_a N_d N_a (C C C) (S (C C))        Q1 = N_d N_a N_d N_a (C (C C C)) (C S C)
# (stage407_sparse.py: on d ≤ 300, a ≤ 30 with NO unknown point, the certified-divergent set of Q0 is exactly
#  d − T(a) − 2a ∈ {−6, −4, −3, −1, 1} for 2 ≤ a ≤ 22, T(a) = a(a+1)/2; that of Q1 is d − T(a) − 2a ∈ {2, −17}.)
# THE MECHANISM (decoded from traces; checked here on ranges, and uniform in the tail R by construction):
#   ENTRY  N_d N_a N_d N_a R ⟶^{6a+2} S N_{d−a} N_{d−a−1} N_a R                     (a + 1 ≤ d; the triple
#          countdown T(d, a, d), second case, with N_a riding)
#   ROUND  S N_P N_{P−1} N_{Q+1} R ⟶^{6Q+13} S N_{P−Q−2} N_{P−Q−3} N_Q R            (P ≥ Q + 3)
#          = 4 steps (S copies N_{Q+1}; two rotations) to N_{P−1} N_{Q+1} N_{P−1} N_Q R, then the Stage 405
#          triple countdown T(P−1, Q+1, P−1), second case. S DUPLICATES the counter each round: one copy is
#          consumed against P, the other survives decremented — P falls by Q + 2 while Q falls by 1.
#   So after the entry and a rounds (if every round is legal) the state is S N_r N_{r−1} S R with
#          r = d − a − Σ_{j=1}^{a} (j + 1) = d − 2a − T(a):  THE TRIANGULAR DESCENT computes d − T(a) − 2a.
#   ENDGAME fixed facts per tail: S N_r N_{r−1} S R halts / diverges as a function of r alone; a round that is
#          illegal (P ≤ Q + 2, i.e. r small) exits into other shapes (the offsets −6 … −1, −17).
# Checks: (1) ENTRY and (2) ROUND on ranges (exact step count and exact result, two different tails),
#         (3) the endgame fate of S N_r N_{r−1} S R for r = 1..60 (both tails),
#         (4) the full family on the parabola neighbourhoods d = T(a) + 2a + c, c ∈ [−40, 8], for a ≤ AMAX, plus
#             every d ≤ DFAR for a ≤ 12: the N-set is compared with the offset prediction.
# Usage: python3 probes/stage407_quadratic.py 40 400
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *
AMAX, DFAR = int(sys.argv[1]), int(sys.argv[2])
X0, Y0 = (('C', 'C'), 'C'), ('S', ('C', 'C'))
X1, Y1 = ('C', (('C', 'C'), 'C')), (('C', 'S'), 'C')
FAMS = {'Q0': (X0, Y0, {-6, -4, -3, -1, 1}), 'Q1': (X1, Y1, {2, -17})}
T = lambda a: a * (a + 1) // 2
def head_steps_to(hp, t, target, maxn):
    L, R, app = hp.L, hp.R, hp.app
    h = t; stack = []
    while h > 1: stack.append(R[h]); h = L[h]
    for n in range(maxn + 1):
        w = h
        for a in reversed(stack): w = app(w, a)
        if w == target: return n
        if len(stack) < 3: return None
        f = stack.pop(); g = stack.pop(); x = stack.pop()
        if h == S: stack.append(app(g, x)); stack.append(x)
        else: stack.append(g); stack.append(x)
        h = f
        while h > 1: stack.append(R[h]); h = L[h]
    return None
hp = Heap()
def N(j): return hp.num(j)
def sp(*xs):
    t = xs[0]
    for x in xs[1:]: t = hp.app(t, x)
    return t
tails = [(build(hp, X0, {}), build(hp, Y0, {})), (build(hp, X1, {}), build(hp, Y1, {}))]
t0 = time.time(); bad = 0; n = 0
for (x, y) in tails:
    for d in range(1, 41):
        for a in range(0, d):
            n += 1; k = head_steps_to(hp, sp(N(d), N(a), N(d), N(a), x, y), sp(S, N(d - a), N(d - a - 1), N(a), x, y), 6 * a + 2)
            if k != 6 * a + 2: bad += 1
print(f"(1) ENTRY  N_d N_a N_d N_a R ⟶^(6a+2) S N_(d−a) N_(d−a−1) N_a R : {n} cases (a < d ≤ 40, two tails), failures {bad}")
bad = 0; n = 0
for (x, y) in tails:
    for Q in range(0, 25):
        for P in range(Q + 3, Q + 45):
            n += 1; k = head_steps_to(hp, sp(S, N(P), N(P - 1), N(Q + 1), x, y), sp(S, N(P - Q - 2), N(P - Q - 3), N(Q), x, y), 6 * Q + 13)
            if k != 6 * Q + 13: bad += 1
print(f"(2) ROUND  S N_P N_(P−1) N_(Q+1) R ⟶^(6Q+13) S N_(P−Q−2) N_(P−Q−3) N_Q R : {n} cases (Q < 25, P ≥ Q+3), failures {bad}")
for name, (X, Y, offs) in FAMS.items():
    # direct construction (fresh heap per run)
    out = ''
    for r in range(1, 61):
        h2 = Heap(); t = h2.app(h2.app(h2.app(h2.app(h2.app(S, h2.num(r)), h2.num(r - 1)), S), build(h2, X, {})), build(h2, Y, {}))
        out += normalize(h2, t, 100000, 1000000)[0]
    print(f"(3) ENDGAME {name}: fate of S N_r N_(r−1) S R for r = 1..60: {out}")
print(f"    [{time.time()-t0:.0f}s]", flush=True)
for name, (X, Y, offs) in FAMS.items():
    fam = from_spine(['D', 'A', 'D', 'A', X, Y])
    viol = []; cnt = {'H': 0, 'N': 0, 'U': 0}; seen = set()
    pts = [(a, T(a) + 2 * a + c) for a in range(2, AMAX + 1) for c in range(-40, 9)]
    pts += [(a, d) for a in range(0, 13) for d in range(0, DFAR + 1)]
    for (a, d) in pts:
        if d < 0 or (a, d) in seen: continue
        seen.add((a, d))
        h2 = Heap(); f = normalize(h2, build(h2, fam, {'A': a, 'D': d}), 200000, 2000000)[0]
        cnt[f] += 1
        pred_N = a >= 4 and a < d and (d - T(a) - 2 * a) in offs     # a ≥ 4: past the small-a exceptions
        if a >= 4 and a < d and (f == 'U' or (f == 'N') != pred_N): viol.append((a, d, d - T(a) - 2 * a, f))
    print(f"(4) {name} = {render(fam)}: {len(seen)} points (parabola band c ∈ [−40, 8] for 2 ≤ a ≤ {AMAX}; all d ≤ {DFAR} "
          f"for a ≤ 12): {cnt};  on 4 ≤ a < d, violations of 'N ⇔ d − T(a) − 2a ∈ {sorted(offs)}': {len(viol)} {viol[:10]}"
          f"  [{time.time()-t0:.0f}s]", flush=True)
