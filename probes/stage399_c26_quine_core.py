# Stage 399b Q1 (cont.): QUINE CORES. A uniform iterated halving needs the core to regenerate itself:
# a closed T over {S,C} with  T N j J1 J2 ->* N T ...  (F1: fresh back word = T, N nowhere else)
# or ->* N j T ... (F2: behind the dead scratch). Stage399_c26_core_search found no D with D D -> N (D D);
# this census drops the D D shape: every T up to 10 leaves, head-only march, fuel 80, size cap 400.
# Also recorded: T whose march reaches head N with T occurring as a proper subterm of an argument
# (the copy survives but wrapped) -- the "wrapped quine" near misses.
import sys
sys.path.insert(0, 'probes')
from stage399_c26_lib import *
from stage399_c26_core_search_helpers import terms, march, contains
hits, wrapped = [], []
for n in range(1, 11):
    cnt = 0
    for T in terms(n, ('S', 'C')):
        cnt += 1
        e = march(build(T, ['N', 'j', 'J1', 'J2']), fuel=80)
        if e is None: continue
        h, args = spine(e)
        if h != 'N' or not args or any(has(a, 'N') for a in args): continue
        if args[0] == T or (len(args) > 1 and args[0] == 'j' and args[1] == T):
            hits.append((n, render(T), render(e)))
        elif any(a != T and contains(a, T) for a in args) and len(wrapped) < 10:
            wrapped.append((n, render(T), render(e)))
    print(f"leaves={n}: {cnt} T; quine hits {len(hits)}; wrapped near misses so far {len(wrapped)}", flush=True)
print("quine hits:", hits[:10])
print("wrapped:", wrapped)
