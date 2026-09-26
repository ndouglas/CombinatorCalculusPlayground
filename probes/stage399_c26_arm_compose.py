# Stage 399b (C26) Q3: DO THE ARM COUNTER AND THE P/K LAYER COMPOSE?
# The arm counter (Stage 383-384, sc_reader_cycle_k) keeps its state as two arms directly behind the
# word: word b1 b2 ... ; a sigma1 cell C C r fires  C C r b1 b2 -> b1 b2 r  (the ARM runs next, with
# the other arm and the rest). The P/K layer keeps the back word directly behind the word (F1: W B J).
# The burial (stage399_c26_kstar.py): anything BEHIND the back word is buried one slot per push, so
# arms must sit AHEAD of the back word: the joint format is  W b1 b2 B J.
# Census A (push through the arms): instruction a over {S,C,p} (p = opaque payload), <= 8 leaves, on
#   C (C a) W b1 b2 B J Z   (W, b1, b2, B, J, Z opaque), head-only march; success = head W with
#   (b1,b2) or (b2,b1) as its first two arguments and a pushed back word (a term containing p and B,
#   not B itself) as third or fourth argument  --  i.e. one push with the counter state intact.
# Census B (the arms see the push): does any arm program b over {S,C,p} <= 7 leaves, running as the
#   head after a sigma1 cell (b b2 r B J -> r b' b2' B' J', r relaunched with arms and a grown B'),
#   push onto B? Success = head r, first two args free of B, some later arg contains p and B (not bare B).
import sys
sys.path.insert(0, 'probes')
from stage399_c26_lib import *
from stage399_c26_core_search_helpers import terms, march
def pushed(t): return isinstance(t, tuple) and has(t, 'p') and has(t, 'B')
A = []
for n in range(1, 9):
    c = 0
    for a in terms(n, ('S', 'C', 'p')):
        if not has(a, 'p'): continue
        c += 1
        e = march(build(cell(a, 'W'), ['b1', 'b2', 'B', 'J', 'Z']), fuel=60)
        if e is None: continue
        h, args = spine(e)
        if h != 'W' or len(args) < 3: continue
        if (args[0], args[1]) not in (('b1', 'b2'), ('b2', 'b1')): continue
        if any(pushed(x) for x in args[2:4]): A.append((n, render(a), render(e)))
    print(f"A leaves={n}: {c} instructions; push-through-arms hits so far {len(A)}", flush=True)
print("A hits:", A[:10])
Bh = []; Bnear = 0
for n in range(1, 8):
    c = 0
    for b in terms(n, ('S', 'C', 'p')):
        c += 1
        e = march(build(b, ['b2', 'r', 'B', 'J', 'Z']), fuel=60)
        if e is None: continue
        h, args = spine(e)
        if h != 'r' or len(args) < 3: continue
        if any(has(x, 'B') for x in args[:2]): continue
        if any(pushed(x) for x in args[2:]):
            Bh.append((n, render(b), render(e)))
    print(f"B leaves={n}: {c} arms; arm-pushes-onto-B hits so far {len(Bh)}", flush=True)
print("B hits (smallest 12):", Bh[:12])
