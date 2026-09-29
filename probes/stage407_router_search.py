# Stage 407b: ROUTER SEARCH — designing a SECOND countdown behind the first (slope-2 and sum testers).
# After the tester's triple countdown, N_d N_a N_d X T ⟶^{6d} S N_x S X T (x = a − d ≥ 0), and for x ≥ 1
#     S N_x S X T → N_x X (S X) T ⟶² X (S X) N_{x−1} T.
# So a closed X with the SYMBOLIC head reduction (z, n, r1, r2, … opaque variables, never reduced)
#     X (S X) z n r1 r2  ⟶*  n z n r1 r2            (ROUTE-1: re-enter a triple countdown on (n, z, n))
# turns  N_d N_a N_d X N_e P Q  into  N_e N_{a−d−1} N_e P Q  — the Stage 405 equality tester on (a−d−1, e):
# halting would then be exactly a − d − 1 = e (for a ≥ d + 1; other points decided separately), i.e. the line
# a = 2d + 1 when e = d (the hole D used three times) and the plane a = d + e + 1 with a third numeral.
# Variants searched: target head states  n z n r1 r2 (ROUTE-1),  n z n  followed by anything ending r1 r2
# (ROUTE-1*: then the tail must be re-designed), and z n z / n n z / z z n (other triples).
# Because every step is symbolic in z, n, r_i, a hit is a uniform (all x ≥ 1, all e) head reduction — the
# Lean shape is a fixed chain of S/C steps with opaque arguments, like sc_pq_entry.
# MODE two (the exact-line version): X (S X) z n m r1 r2 ⟶* n z m r1 r2 with z, n, m distinct — then
#     N_d N_a N_d X N_d N_d P Q ⟶* N_d N_{a−d−1} N_d P Q  (the Stage 405 tester on (a − d − 1, d)): a = 2d + 1 exactly,
#     N_d N_a N_d X N_e N_e P Q ⟶* the tester on (a − d − 1, e): a = d + e + 1.
# Usage: python3 probes/stage407_router_search.py 8 [one|two]     (closed normal forms X with ≤ 8 leaves)
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import closed_normal, render

VARS = ('z', 'n', 'm', 'r1', 'r2', 'r3')
MODE = sys.argv[2] if len(sys.argv) > 2 else 'one'   # 'one': X (S X) z n r…;  'two': X (S X) z n m r…
def spine(t):
    args = []
    while isinstance(t, tuple): args.append(t[1]); t = t[0]
    return t, args[::-1]
def head_run(t, maxsteps=200, cap=300):
    """symbolic head reduction; returns (head, args, steps) when the head is a variable or stuck."""
    h, args = spine(t)
    for n in range(maxsteps + 1):
        if h in VARS: return h, args, n
        if len(args) < 3: return h, args, n
        f, g, x = args[0], args[1], args[2]
        new = ((f, x), (g, x)) if h == 'S' else ((f, x), g)
        h, na = spine(new); args = na + args[3:]
        if sum(size(a) for a in args) > cap: return None
    return None
def size(t): return size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1
def build(h, args):
    for a in args: h = (h, a)
    return h
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
hits = {}
nX = 0
for m in range(1, MAX + 1):
    for X in closed_normal(m):
        nX += 1
        inp = ['z', 'n', 'r1', 'r2', 'r3'] if MODE == 'one' else ['z', 'n', 'm', 'r1', 'r2', 'r3']
        r = head_run(build(X, [('S', X)] + inp))
        if r is None: continue
        h, args, st = r
        if h not in ('z', 'n', 'm') or len(args) < 2: continue
        if args[0] not in ('z', 'n', 'm') or args[1] not in ('z', 'n', 'm'): continue
        tri = (h, args[0], args[1])
        rest = [render(a) for a in args[2:]]
        key = (''.join(x[0] for x in tri), 'exact-tail' if rest == ['r1', 'r2', 'r3'] else 'other-tail')
        if MODE == 'two' and set(tri) != {'z', 'n', 'm'}: continue
        hits.setdefault(key, []).append((m, render(X), st, rest))
print(f"mode {MODE}; (filter: head and first two arguments among the variables; mode two: exactly z, n, m)\nclosed normal forms X ≤ {MAX} leaves: {nX}")
for key in sorted(hits):
    L = hits[key]
    print(f"\n[{key[0]} + {key[1]}]  {len(L)} routers; smallest:")
    for (m, x, st, rest) in L[:8]:
        mm = 'm ' if MODE == 'two' else ''
        print(f"   X = {x}   ({m} leaves)   X (S X) z n {mm}r1 r2 r3 ⟶^{st}  {key[0][0]} {key[0][1]} {key[0][2]}  " + ' '.join(f'[{r}]' for r in rest))
