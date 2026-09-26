# Stage 399c: THE σ₁ DANCE. The one irregular lead of the fate-spectrum census (stage399_fate_spectrum):
# the 6-leaf context E = H (S (C S C)) S applied to the all-σ₁ word w_k = (C C)^k S, i.e. the term
#     w_k (S (C S C)) S,     w_0 = S,  w_{k+1} = C C w_k.
# Part 1: an independent leftmost-outermost normalizer (head-reduce, then normalize arguments left to
#   right) with fuel and a size cap; prints each k's fate. HALT is exact; U-size / U-fuel is UNKNOWN.
# Part 2: the dance trace. The spine is printed with σ₁ numerals abbreviated N_j = (C C)^j S (other
#   compound arguments as [size]); only states with head S are shown — the phase boundaries.
# Reading: the run is a subtractive register machine on the spine's numerals (pairs N_a N_{a-1} count
#   down together, remainders are passed on); the fate of k is decided when that arithmetic ends —
#   in a normal form, or in an S S S… explosion (divergence NOT certified here).
# Usage: python3 probes/stage399_sig1_dance.py [K=40] [FUEL=200000] [trace ks, e.g. 9,10,13]
import sys
sys.setrecursionlimit(1000000)
class Budget(Exception): pass

def size(t):
    n = 0; st = [t]
    while st:
        x = st.pop()
        if isinstance(x, tuple): st.append(x[0]); st.append(x[1])
        else: n += 1
    return n

def nf(t, fuel, cap):
    h = t; args = []
    while True:
        while isinstance(h, tuple): args.append(h[1]); h = h[0]
        if len(args) >= 3 and h in ('S', 'C'):
            f = args.pop(); g = args.pop(); x = args.pop()
            fuel[0] -= 1
            if fuel[0] < 0: raise Budget('fuel')
            h = ((f, x), (g, x)) if h == 'S' else ((f, x), g)
            if len(args) % 64 == 0 and size(h) + sum(map(size, args)) > cap: raise Budget('size')
            continue
        break
    res = h
    for a in reversed(args): res = (res, nf(a, fuel, cap))
    return res

def step(t):
    h = t; args = []
    while isinstance(h, tuple): args.append(h[1]); h = h[0]
    args.reverse()
    if h in ('S', 'C') and len(args) >= 3:
        f, g, x = args[0], args[1], args[2]
        n = ((f, x), (g, x)) if h == 'S' else ((f, x), g)
        for a in args[3:]: n = (n, a)
        return n
    for i, a in enumerate(args):
        s = step(a)
        if s is not None:
            n = h
            for j, b in enumerate(args): n = (n, s if j == i else b)
            return n
    return None

def w(k):
    t = 'S'
    for _ in range(k): t = (('C', 'C'), t)
    return t

def num(a):
    j = 0
    while isinstance(a, tuple) and a[0] == ('C', 'C'): a = a[1]; j += 1
    return j if a == 'S' else None

def show(a):
    if a in ('C', 'S') and num(a) is None: return a
    j = num(a)
    return f"N{j}" if j is not None else f"[{size(a)}]"

X = ('S', (('C', 'S'), 'C'))
K = int(sys.argv[1]) if len(sys.argv) > 1 else 40
FUEL = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
TRACE = [int(a) for a in sys.argv[3].split(',')] if len(sys.argv) > 3 else [9, 10, 11, 13]

print(f"== fates of w_k (S (C S C)) S, k = 0..{K}, fuel {FUEL}, size cap {FUEL}")
halts = []
for k in range(K + 1):
    fuel = [FUEL]
    try:
        r = nf(((w(k), X), 'S'), fuel, FUEL)
        halts.append(k); print(f"  k={k:3d} HALT  steps {FUEL - fuel[0]:7d}  |nf| {size(r)}")
    except Budget as e:
        print(f"  k={k:3d} U-{e}  after {FUEL - fuel[0]} steps")
    except RecursionError:
        print(f"  k={k:3d} U-rec")
print("  halting k:", halts)

for k in TRACE:
    print(f"== dance trace k={k} (states with head S; N_j = (C C)^j S)")
    t = ((w(k), X), 'S'); n = 0
    while t is not None and n < 2000 and size(t) < 3000:
        h = t; args = []
        while isinstance(h, tuple): args.append(h[1]); h = h[0]
        args.reverse()
        if h == 'S': print(f"  {n:5d} S " + ' '.join(show(a) for a in args))
        t = step(t); n += 1
    print(f"  END step {n}: " + ("normal form" if t is None else f"size {size(t)} (explosion)"))
