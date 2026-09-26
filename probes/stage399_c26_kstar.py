# Stage 399b (C26) THE BURIAL, and a fix. Verified in stage399_c26_halving.out: every (P,K) pair leaves
# its killed scratch X B at position 2, in front of everything that was behind the back word, so after a
# pass over m pairs the old externals sit at depth m+2: a copy, a continuation or an arm pair placed
# behind the back word is buried by the REGISTER VALUE ITSELF, and no fixed core can fetch it (this is
# why stage399_c26_copy_read.py finds 0 successes). Also verified here: the Stage 389 scratch is NOT
# dead when the stale word's top cell is a PUSH: cell(P g, r) B ->4 r B (g B) re-runs the stale word.
# FIX CANDIDATE: an ACCUMULATING KILL K* that folds the scratch into the single junk slot J as a
# partial application:   cell(K*, W') X B J R  ->*  W' B T R,  T built from X and J only, T normal
# whenever X, J are (head S or C with <= 2 args, or no redex). Census: instructions a over {S,C} up to
# 9 leaves, head-only march on  C (C a) W X B J R Z  (all opaque), success = head W, args [B, T, R, Z].
import sys
sys.path.insert(0, 'probes')
from stage399_c26_lib import *
from stage399_c26_core_search_helpers import terms, march
print("stale-scratch deadness (full leftmost-outermost, opaque g r B):")
for X in [cell(P('g'), 'r'), cell(K, 'r')]:
    r = normalize(app(X, 'B'))
    print(f"   {render(app(X,'B'))}  ->  {render(r[1])}   ({'RUNS the stale rest r' if spine(r[1])[0]=='r' else 'stuck'})")
hits = []
for n in range(1, 10):
    c = 0
    for a in terms(n, ('S', 'C')):
        c += 1
        e = march(build(cell(a, 'W'), ['X', 'B', 'J', 'R', 'Z']), fuel=60)
        if e is None: continue
        h, args = spine(e)
        if h != 'W' or len(args) != 4 or args[0] != 'B' or args[2:] != ['R', 'Z']: continue
        T = args[1]
        if has(T, 'B') or not (has(T, 'X') and has(T, 'J')): continue
        if lm(T) is not None: continue
        hits.append((n, render(a), render(T)))
    print(f"leaves={n}: {c} instructions; accumulating kills so far {len(hits)}", flush=True)
print("smallest accumulating kills K* (instruction, junk slot T):")
for h in hits[:12]: print("   ", h)
