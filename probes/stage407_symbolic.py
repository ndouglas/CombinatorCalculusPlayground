# Stage 407b: THE UNIFORM (SYMBOLIC) FACTS behind the slope-2 / sum testers of stage407_slope2.py.
# A symbolic {S,C} reducer: atoms S, C, opaque variables (never reduced, never heads), and symbolic numerals
# ('N', k) = N_{Y+k} for an OPAQUE Y ≥ 0. Rules, each an exact {S,C} leftmost-outermost step count:
#   S f g x → f x (g x)  (1)      C x y z → x z y  (1)
#   N_{Y+k} a b → a b N_{Y+k−1}  (2 steps: C C N a b → C a N b → a b N; needs k ≥ 1)
#   N_{Y+k} a   → C a N_{Y+k−1}  (1 step, k ≥ 1; then C with two arguments is head-normal)
#   N_Y as a head with arguments: UNKNOWN (Y could be 0) — the check fails rather than guess.
# A check that succeeds is therefore a derivation valid for EVERY value of Y (and of every variable): the Lean shape
# is a fixed chain of steps with opaque arguments, like sc_pq_entry / sc_pq_cycle (Stage 406).
# Checked facts (U = C S C, P = S C C U, Q = C (C C S); M R = C U (C (C U)) (C (C (C U))) R — a head 5-cycle that
# reads nothing of R: Stage 406's L R = M (C U (C (C U)) :: R) is the special case, and sc_pq_cycle's proof is this one):
#   R1  Xnzz (S Xnzz) z n r1 r2      ⟶^26  n z z r1 r2          (router, z n opaque)
#   R2  Xzmn (S Xzmn) z n m r1 r2    ⟶^18  z m n r1 r2
#   R3  Xnmz (S Xnmz) z n m r1 r2    ⟶^12  n m z r1 r2
#   E0  S S S P Q ⟶ P Q (S P Q), which normalizes (the Stage 406 normal form scEqNf)
#   E1  S N_{Y+1} N_{Y+1} P Q ⟶^k  M R   for all Y, and M r ⟶⁵ M r for opaque r: DIVERGES, uniformly (conservation)
#   E2  S S N_{Y+1} P Q ⟶* a normal form, for all Y                                          HALTS, uniformly
#   E3  the entries  S N_{Y+1} S X T ⟶³ X (S X) N_Y T                                        (x = Y + 1 ≥ 1)
#   K1, K2  the 7-leaf comparator N_a N_d N_d (S (C C) C) (halts ⇔ a ≥ d), see the end of the file
#   G0, G1  endgames of the quadratic families Q0, Q1 (stage407_quadratic.py), see the end of the file
# Usage: python3 probes/stage407_symbolic.py
import sys
sys.setrecursionlimit(100000)
def isnum(t): return isinstance(t, tuple) and t[0] == 'N'
def isapp(t): return isinstance(t, tuple) and t[0] == '@'
def ap(*xs):
    t = xs[0]
    for x in xs[1:]: t = ('@', t, x)
    return t
def spine(t):
    args = []
    while isapp(t): args.append(t[2]); t = t[1]
    return t, args[::-1]
def conv(t):          # nested pairs over 'S','C' (stage407_lib trees) -> symbolic terms
    if isinstance(t, tuple) and not isnum(t) and not isapp(t): return ap(conv(t[0]), conv(t[1]))
    return t
def show(t):
    if isnum(t): return f"N[Y+{t[1]}]" if t[1] else "N[Y]"
    if not isapp(t): return t
    h, args = spine(t)
    return ' '.join([show(h)] + [('(' + show(a) + ')') if isapp(a) else show(a) for a in args])
class Unknown(Exception): pass
def head_step(h, args):
    """one head step; returns (new_head, new_args, cost) or None if head-normal."""
    if h == 'S' and len(args) >= 3:
        f, g, x = args[:3]; nh, na = spine(ap(f, x, ap(g, x))); return nh, na + args[3:], 1
    if h == 'C' and len(args) >= 3:
        x, y, z = args[:3]; nh, na = spine(ap(x, z, y)); return nh, na + args[3:], 1
    if isnum(h) and args:
        if h[1] == 0: raise Unknown(f"N[Y] applied to {len(args)} arguments")
        n1 = ('N', h[1] - 1)
        if len(args) >= 2:
            a, b = args[:2]; nh, na = spine(ap(a, b, n1)); return nh, na + args[2:], 2
        return 'C', [args[0], n1], 1
    return None
def head_run(t, target=None, maxsteps=100000):
    h, args = spine(t); n = 0
    while n <= maxsteps:
        cur = ap(h, *args)
        if target is not None and target(cur): return cur, n
        r = head_step(h, args)
        if r is None: return cur, n
        h, args, c = r; n += c
    raise Unknown('fuel')
def normalize(t, fuel=[0]):
    """full leftmost-outermost normalization; variables and N[Y] (no arguments) are normal atoms."""
    h, args = spine(t)
    while True:
        r = head_step(h, args)
        if r is None: break
        h, args, c = r; fuel[0] += c
        if fuel[0] > 200000: raise Unknown('fuel')
    return ap(h, *[normalize(a, fuel) for a in args])
U = ap('C', 'S', 'C'); P = ap('S', 'C', 'C', U); Q = ap('C', ap('C', 'C', 'S'))
def Lpre(): return ap('C', U, ap('C', ap('C', U)), ap('C', ap('C', ap('C', U))))
def is_L(t):
    h, args = spine(t)
    Lh, La = spine(Lpre())
    return h == Lh and args[:len(La)] == La
Xnzz = conv((('C', (('C', ('S', ('C', 'C'))), ('C', 'C'))), 'S'))
Xzmn = conv((('C', (('C', 'C'), 'C')), (('C', 'S'), 'C')))
Xnmz = conv((('C', (('C', 'C'), 'C')), 'C'))
ok = True
def check(name, cond, msg):
    global ok
    ok &= bool(cond); print(f"{'OK ' if cond else 'FAIL'} {name}: {msg}")
for name, X, inp, out in [('R1', Xnzz, ['z', 'n', 'r1', 'r2'], ['n', 'z', 'z', 'r1', 'r2']),
                          ('R2', Xzmn, ['z', 'n', 'm', 'r1', 'r2'], ['z', 'm', 'n', 'r1', 'r2']),
                          ('R3', Xnmz, ['z', 'n', 'm', 'r1', 'r2'], ['n', 'm', 'z', 'r1', 'r2'])]:
    tgt = ap(*out)
    t, n = head_run(ap(X, ap('S', X), *inp), target=lambda c: c == tgt)
    check(name, t == tgt, f"{show(ap(X, ap('S', X), *inp))} ⟶^{n} {show(t)}")
t = normalize(ap('S', 'S', 'S', P, Q))
check('E0', True, f"S S S P Q ⟶* {show(t)}  (normal form, {len(show(t).split())} symbols)")
t, n = head_run(ap('S', ('N', 1), ('N', 1), P, Q), target=is_L)
check('E1', is_L(t), f"S N[Y+1] N[Y+1] P Q ⟶^{n} M R with R = [{', '.join(show(a) for a in spine(t)[1][4:])}]")
Lh, La = spine(Lpre()); t5, n5 = ap(*([Lh] + La + ['r'])), 0
h, args = spine(t5); cyc = []
for _ in range(5):
    h, args, c = head_step(h, args); n5 += c
check('M-cycle', ap(h, *args) == t5, f"M r ⟶^{n5} M r  (r opaque: an exact head cycle, tail untouched)")
for w in (1, 2, 3):
    try:
        t = normalize(ap('S', 'S', ('N', w), P, Q)); check(f'E2[Y+{w}]', True, f"S S N[Y+{w}] P Q ⟶* {show(t)}")
    except Unknown as e: check(f'E2[Y+{w}]', False, str(e))
X = 'X'
t, n = head_run(ap('S', ('N', 1), 'S', X, 'T'), target=lambda c: spine(c)[0] == 'X')
check('E3', t == ap(X, ap('S', X), ('N', 0), 'T'), f"S N[Y+1] S X T ⟶^{n} {show(t)}")
# THE 7-LEAF COMPARATOR (census, stage407_census_summary): K(a, d) = N_a N_d N_d Z, Z = S (C C) C.
# Triple countdown T(a, d, d): a < d gives S N_y N_y Z (y = d − a ≥ 1); a ≥ d gives S S N_w Z (w = a − d − 1, or
# S S S Z at a = d). So SCWN K(a, d) ⇔ a ≥ d follows from:
#   K1  S N[Y+1] N[Y+1] Z ⟶ H0 := N[Y+1] Z (N[Y+1] Z), and H0 ⟶⁶ H0 N[Y]  (head-prefix repetition: H0 is not SN)
#   K2  S S S Z and S S N[Y+1] Z are normal forms after ≤ 2 steps (w = 0 and w ≥ 1)
Z = ap('S', ap('C', 'C'), 'C')
H0 = ap(('N', 1), Z, ap(('N', 1), Z))
t, n = head_run(ap('S', ('N', 1), ('N', 1), Z), target=lambda c: c == H0)
check('K1a', t == H0, f"S N[Y+1] N[Y+1] Z ⟶^{n} {show(t)}")
tgt = ap(H0, ('N', 0))
t, n = head_run(ap(H0, 'r'), target=lambda c: c == ap(tgt, 'r'))
check('K1b', t == ap(tgt, 'r'), f"H0 r ⟶^{n} H0 N[Y] r  (r opaque)")
for lab, w in (('K2[w=0]', 'S'), ('K2[w=Y+1]', ('N', 1))):
    try:
        t = normalize(ap('S', 'S', w, Z)); check(lab, True, f"S S {show(w)} Z ⟶* {show(t)}")
    except Unknown as e: check(lab, False, str(e))
# THE QUADRATIC FAMILIES (stage407_quadratic.py): Q0 tail R0 = (C C C) (S (C C)), Q1 tail R1 = (C (C C C)) (C S C).
# After ENTRY and a ROUNDs the state is S N_r N_{r−1} S R (r = d − T(a) − 2a ≥ 1). Uniform endgames:
#   G0  S N[Y+3] N[Y+2] S R0 ⟶^24 N[Y] N[Y] N[Y] C C (S (C C)), then the triple countdown T(Y, Y, Y) = (0, 0) (a tie,
#       sc_triple_first) gives S S S C C (S (C C)), a normal form after 3 steps: r ≥ 3 halts, uniformly;
#       r = 2: S N_2 N_1 S R0 normalizes;  r = 1: S N_1 S S R0 has a head-prefix repetition (diverges)
#   G1  S N[Y+3] N[Y+2] S R1 ⟶* N[Y] N[Y] N[Y] C (C S C), then the tie T = (0, 0): S S S C (C S C), normal: r ≥ 3 halts;
#       r = 1 normalizes;  r = 2: S N_2 N_1 S R1 has a head-prefix repetition (diverges)
X0 = ap('C', 'C', 'C'); Y0 = ap('S', ap('C', 'C')); X1 = ap('C', ap('C', 'C', 'C')); Y1 = ap('C', 'S', 'C')
def num(k):                       # concrete numeral N_k as a symbolic term (C C)^k S
    t = 'S'
    for _ in range(k): t = ap('C', 'C', t)
    return t
def prefix_rep(t, maxn=5000):
    h, args = spine(t); seen = {}
    for n in range(maxn):
        for k in range(len(args) + 1):
            key = ap(h, *args[:k])
            if key in seen and seen[key][1] == k: return seen[key][0], n
        seen.setdefault(ap(h, *args), (n, len(args)))
        r = head_step(h, args)
        if r is None: return None
        h, args, c = r
    return None
def canon(t):
    """fold C C N[Y+k] into N[Y+k+1] (the same {S,C} term), recursively, so built numerals compare equal"""
    if not isapp(t): return t
    h, args = spine(t); args = [canon(a) for a in args]
    while h == 'C' and len(args) >= 2 and args[0] == 'C' and isnum(args[1]):
        h = ('N', args[1][1] + 1); args = args[2:]
    return ap(h, *args)
for lab, t, tgt in [('G0[r=Y+3]', ap('S', ('N', 3), ('N', 2), 'S', X0, Y0), ap(('N', 0), ('N', 0), ('N', 0), 'C', 'C', Y0)),
                    ('G1[r=Y+3]', ap('S', ('N', 3), ('N', 2), 'S', X1, Y1), ap(('N', 0), ('N', 0), ('N', 0), 'C', Y1))]:
    t2, n = head_run(t, target=lambda c: canon(c) == tgt)
    check(lab, canon(t2) == tgt, f"{show(t)} ⟶^{n} {show(t2)}")
for lab, t in [('G0[S S S C C Y0]', ap('S', 'S', 'S', 'C', 'C', Y0)), ('G1[S S S C Y1]', ap('S', 'S', 'S', 'C', Y1)),
               ('G0[r=2]', ap('S', num(2), num(1), 'S', X0, Y0)), ('G1[r=1]', ap('S', num(1), 'S', 'S', X1, Y1))]:
    try: nf = normalize(t, [0]); check(lab, True, f"{show(t)} ⟶* normal form {show(nf)}")
    except Unknown as e: check(lab, False, str(e))
for lab, t in [('G0[r=1]', ap('S', num(1), 'S', 'S', X0, Y0)), ('G1[r=2]', ap('S', num(2), num(1), 'S', X1, Y1))]:
    r = prefix_rep(t); check(lab, r is not None, f"{show(t)}: head state after {r[1] if r else '?'} steps extends the one after {r[0] if r else '?'} (head-prefix repetition)")
print('ALL OK' if ok else 'SOME CHECK FAILED')
