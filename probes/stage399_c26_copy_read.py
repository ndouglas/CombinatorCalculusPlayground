# Stage 399b (C26, the Conway route) Q2: THE SHARED BACK WORD, x2 BY A RUNTIME COPY.
# A P/K pass ends as  x N j J...  (core x first, the grown back word N, one dead-ish scratch per pair
# in front of J). If x hands control to a COPY of the front word W that the forced march made before
# the read, the copy pushes onto the SAME back word N: two passes of W = 2x the pushes.
# Two-stage census, head-only march (forced schedule), opaque B, E (continuation), J, payloads p1 p2:
#  stage 1  M over {S,C} <= 7 leaves:  M W B E J  (W opaque)  ->*  head W, first arg B (F1),
#           W occurring again in a later argument (the copy; possibly wrapped g W), E intact.
#  stage 2  for each stage-1 M, the concrete word W = [P(pay p1), K, P(pay p2), K] over an opaque core X
#           is read; at the first head X the core is instantiated by every x
#           (X := x everywhere, the copy's core too; x over {S,C} <= 6 leaves; states deduplicated)
#           and the march continued. SUCCESS: the head is E
#           and some argument decodes to the cells [p2,p1,p2,p1] over B (4 pushes = 2 passes), with
#           no other argument holding a p-cell over B.  Junk of successes is then normalized with
#           closed stand-ins (B := C C, E, J, p's opaque) to see whether it is inert.
import sys
sys.path.insert(0, 'probes')
from stage399_c26_lib import *
from stage399_c26_core_search_helpers import terms, march

def subst(t, v, s):
    if t == v: return s
    if not isinstance(t, tuple): return t
    return app(subst(t[1], v, s), subst(t[2], v, s))
def occ(t, v):
    if not isinstance(t, tuple): return 1 if t == v else 0
    return occ(t[1], v) + occ(t[2], v)

LM = 7
LX = 6   # core leaves in stage 2
stage1 = []
for n in range(1, LM + 1):
    c = 0
    for M in terms(n, ('S', 'C')):
        c += 1
        e = march(build(M, ['W', 'B', 'E', 'J']), fuel=40)
        if e is None: continue
        h, args = spine(e)
        if h != 'W' or not args or args[0] != 'B': continue
        if occ(e, 'W') < 2 or occ(e, 'E') != 1 or occ(e, 'B') != 1: continue
        stage1.append((M, e))
    print(f"stage 1 leaves={n}: {c} M, copy-and-read candidates so far {len(stage1)}", flush=True)
for M, e in stage1[:12]: print("   M =", render(M), " ->", render(e))

Wx = word([P(pay('p1')), K, P(pay('p2')), K], 'X')
target = word(['p2', 'p1', 'p2', 'p1'], 'B')
cores = [x for n in range(1, LX + 1) for x in terms(n, ('S', 'C'))]
print(f"stage 2: {len(stage1)} M x {len(cores)} cores")
succ = []; pass2 = 0
states = {}
for M, _ in stage1:
    t = march(subst(build(M, ['W', 'B', 'E', 'J']), 'W', Wx), fuel=200)
    if t is None or spine(t)[0] != 'X': continue
    states.setdefault(t, M)
print(f"   distinct states at the first core call (head X): {len(states)} (from {len(stage1)} M)")
for t, M in sorted(states.items(), key=lambda kv: size(kv[1]))[:6]:
    print("     e.g. M =", render(M), " first core call:", render(t)[:200])
for t, M in states.items():
    for x in cores:
        u = march(subst(t, 'X', x), fuel=300, maxsize=800)
        if u is None: continue
        h, args = spine(u)
        if h != 'E': continue
        if target in args:
            succ.append((M, x, u))
        elif any(isinstance(a, tuple) and has(a, 'p1') for a in args):
            pass2 += 1
print(f"stage 2 SUCCESSES (head E, [p2,p1,p2,p1] over B as an argument): {len(succ)};"
      f" other head-E endings holding pushes: {pass2}")
succ.sort(key=lambda s: size(s[0]) + size(s[1]))
for M, x, u in succ[:10]:
    print(f"   M = {render(M)}   core x = {render(x)}")
    print(f"      end: {render(u)[:400]}")
if succ:
    M, x, u = succ[0]
    print("== smallest success, full trace ==")
    t0 = subst(build(M, ['W', 'B', 'E', 'J']), 'W', subst(Wx, 'X', x))
    tr = run(t0, 400)
    for s in tr: print("   ", render(s)[:260])
    print("== junk check: closed stand-ins B := C C (a normal form), continue full normalization ==")
    h, args = spine(tr[-1])
    for i, a in enumerate(args):
        a2 = subst(a, 'B', app('C', 'C'))
        r = normalize(a2, fuel=20000)
        print(f"   arg {i}: normal already: {lm(a2) is None}; normalizes: {r[0]}; nf holds p1: {has(r[1],'p1')};"
              f" nf = {render(r[1])[:150]}")
