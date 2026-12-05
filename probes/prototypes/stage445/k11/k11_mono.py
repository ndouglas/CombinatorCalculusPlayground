# is U (unapplied Y copies, tree count) non-decreasing along EVERY reduction step (any position; Y x -> twinN x for
# an applied copy) from C[Y]?  (1) exhaustive BFS over reducts to depth D (state cap); (2) random reduction sequences.
# A step that decreases U is printed.  U non-decreasing from U = 1 => no reduct with all copies applied.
import sys, random, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
from k11_join import steps, U, TW1
ctx, pos, Dp, cap, nseq, L = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
st = Store(3_000_000)
with D._deep():
    term = st.parse(ctx.replace('H', '(' + TW1 + ')')); t0 = replace_at(st, term, pos, Y)
    frontier = [t0]; seen = {t0}; dec = 0; nsteps = 0; minU = U(st, t0)
    try:
        for d in range(Dp):
            nxt = []
            for t in frontier:
                ut = U(st, t)
                for v in steps(st, t, 10_000):
                    nsteps += 1; uv = U(st, v)
                    if uv < ut:
                        dec += 1
                        if dec <= 3: print('DECREASE', ut, '->', uv, st.show(t, 150), '=>', st.show(v, 150))
                    minU = min(minU, uv)
                    if v not in seen and len(seen) < cap: seen.add(v); nxt.append(v)
            frontier = nxt
            print('BFS depth %d: states %d, steps checked %d, decreases %d, min U %d' % (d + 1, len(seen), nsteps, dec, minU), flush=True)
            if not frontier: break
    except Budget: print('store cap (BFS)')
    rng = random.Random(5); rdec = 0; rsteps = 0; rmin = 10**18
    for s in range(nseq):
        st = Store(400_000); term = st.parse(ctx.replace('H', '(' + TW1 + ')')); t = replace_at(st, term, pos, Y)
        try:
            for k in range(L):
                vs = steps(st, t, 400)
                if not vs: break
                v = rng.choice(vs); rsteps += 1
                if U(st, v) < U(st, t): rdec += 1
                t = v; rmin = min(rmin, U(st, t))
                if st.SZ[t] > 20000: break
        except Budget: pass
    print('random: %d sequences, %d steps, decreases %d, min U %d' % (nseq, rsteps, rdec, rmin))
print('peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
