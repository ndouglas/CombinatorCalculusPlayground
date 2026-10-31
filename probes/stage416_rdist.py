# Stage 416: distribution of r = number of root steps an engine makes between fixing consecutive permanent items
# (Theorem A, notes §10: r = 0 means the bottom item is pushed back unchanged as the next permanent item; r = 1 means
# the bottom item is kept and wrapped once). Also: how often is the stream item literally the previous bottom?
import sys, time
import stage416_hc as H
N = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 200
allt = [t for n in range(1, N + 1) for t in H.terms(n)]
nohnf = [t for t in allt if H.nf(t) is None and H.hnf(t) is None]
dist = {}; first = {}; terms_with_r0_later = 0; tot_terms = 0
t0 = time.time()
for t in nohnf:
    us = H.head_items(t, K)
    lens = [len(H.spine(u)) for u in us]
    m = min(lens[K // 2:])
    q = max(m - 3, 0)
    if q < 2: continue
    tot_terms += 1
    # permanent item j (1-based from the bottom) sits at depth j; the engine above it has spine lens[s] - j;
    # its root steps are the steps s with lens[s] - j == 3, counted after item j is in place (never consumed later).
    # time when item j is in place: last step s with lens[s] <= j + 2 (it is consumed there) ... we take s0 = 0 and
    # count only steps with lens[s] - j == 3 that occur after the last time lens[s] <= j + 2 (item j (re)placed).
    rs = []
    for j in range(1, q + 1):
        last_consumed = max([s for s in range(K + 1) if lens[s] <= j + 2], default=-1)
        r = sum(1 for s in range(last_consumed + 1, K + 1) if lens[s] - j == 3)
        rs.append(r)
    for j, r in enumerate(rs):
        key = min(r, 5)
        dist[key] = dist.get(key, 0) + 1
    if any(r == 0 for r in rs[1:]): terms_with_r0_later += 1
print(f"<= {N}, K={K}: {tot_terms} no-hnf terms with >= 2 permanent items; r distribution over (term, item) pairs "
      f"(5 = '>=5'): {sorted(dist.items())}; terms with an r=0 step after the first item: {terms_with_r0_later} ({time.time()-t0:.0f}s)")
