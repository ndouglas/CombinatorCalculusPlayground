# Stage 399b (C26, the Conway route) Q1: THE HANDOFF CORE. After one P/K read pass the state is
#   x N j_1 ... j_m J...      (N = the pushed word, top first; m = #pairs dead scratches in front of J)
# (verified in stage399_c26_halving.py). To iterate, the core x must start reading N with a fresh back
# word in F1 (N y' J'...) or in F2 behind one dead scratch (N j y' J'...). Three censuses, head-only
# (forced march), opaque N, j, J1, J2 (never fire):
#   A  x over {S,C,h} (h = an opaque "fresh back word supplied inside the core"):  x N j J1 J2
#      success F1: head N, first arg h, N/h nowhere else;  success F2: head N, second arg h, first arg j.
#   B  self-reproducing core: D over {S,C}; run D D N j J1 J2; success: head N and first arg == D D
#      (the fresh back word is a copy of the core itself), N nowhere else.
#   C  as B but the fresh back word may be any closed T whose own run T N' j' ... re-produces T
#      (checked by re-running once): covered by B's equality test only; C records near-misses
#      where head N is reached with a closed first argument containing D.
import sys, itertools
sys.path.insert(0, 'probes')
from stage399_c26_lib import *
from functools import lru_cache

@lru_cache(None)
def shapes(n):
    if n == 1: return [None]
    out = []
    for k in range(1, n):
        for l in shapes(k):
            for r in shapes(n - k): out.append((l, r))
    return out
def fill(sh, it):
    if sh is None: return next(it)
    l = fill(sh[0], it); r = fill(sh[1], it); return app(l, r)
def terms(n, alpha):
    for sh in shapes(n):
        for labs in itertools.product(alpha, repeat=n):
            yield fill(sh, iter(labs))

def march(t, fuel=60, maxsize=400):
    for _ in range(fuel):
        h, args = spine(t)
        if h not in ('S', 'C'): return t
        u = head_step(t)
        if u is None: return t
        t = u
        if size(t) > maxsize: return None
    return None

A_F1, A_F2 = [], []
for n in range(1, 9):
    cnt = 0
    for x in terms(n, ('S', 'C', 'h')):
        if not has(x, 'h'): continue
        cnt += 1
        e = march(build(x, ['N', 'j', 'J1', 'J2']))
        if e is None: continue
        h, args = spine(e)
        if h != 'N' or not args: continue
        if any(has(a, 'N') for a in args): continue
        if args[0] == 'h' and not any(has(a, 'h') for a in args[1:]):
            A_F1.append((n, render(x), render(e)))
        if len(args) > 1 and args[0] == 'j' and args[1] == 'h':
            A_F2.append((n, render(x), render(e)))
    print(f"A  leaves={n}: {cnt} cores containing h; F1 hits so far {len(A_F1)}, F2 hits so far {len(A_F2)}", flush=True)
print("A F1 (fresh back word first) smallest:", A_F1[:8])
print("A F2 (behind the scratch) smallest:", A_F2[:8])

B_hits, B_near = [], []
for n in range(1, 10):
    cnt = 0
    for D in terms(n, ('S', 'C')):
        cnt += 1
        DD = app(D, D)
        e = march(build(DD, ['N', 'j', 'J1', 'J2']))
        if e is None: continue
        h, args = spine(e)
        if h != 'N' or not args: continue
        if any(has(a, 'N') for a in args): continue
        if args[0] == DD: B_hits.append((n, render(D), render(e)))
        elif len(args) > 1 and args[1] == DD and args[0] == 'j': B_hits.append((n, render(D), 'F2: ' + render(e)))
        elif len(B_near) < 12: B_near.append((n, render(D), render(e)))
    print(f"B  leaves={n}: {cnt} D; self-reproducing hits so far {len(B_hits)}", flush=True)
print("B hits:", B_hits[:10])
print("B near misses (head N reached, first arg not D D):", B_near)
