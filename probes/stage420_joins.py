# Stage 420: Theorem C says an engine recurrence of period p makes c_i ~ c_{i+p} for every item. For each lazy-periodic
# survivor (period p from item s), try to JOIN c_i with c_{i+p} (conv certificate, then bounded BFS over reducts); a
# certified non-join would refute the recurrence, joins would support it.
import sys, time
import stage416_hc as H
from stage417_decreasing import parse
SURV = [("S (S (S S S S)) (S (S S)) (S S)", 0, 3), ("S (S (S S (S S))) (S (S S)) (S S)", 0, 3),
        ("S (S (S (S S S))) (S (S S)) (S S)", 1, 3), ("S (S S S) S (S S (S S (S S) S))", 55, 3),
        ("S (S S S) S (S S (S S S S S))", 55, 3)]
B = int(sys.argv[1]) if len(sys.argv) > 1 else 10
for s, st, p in SURV:
    H.reset(); t = parse(s); items = H.permanent_items(t, 400)
    print(f"\n{s}: {len(items)} items, period {p} from {st}", flush=True)
    for i in range(st, min(st + 6, len(items) - p)):
        a, b = items[i], items[i + p]; t0 = time.time()
        cv = H.conv(a, b, 24)
        try:
            bfs = H.joinable_bfs(a, b, max(H.LV[a], H.LV[b]) + B)
        except H.BudgetExceeded: bfs = 'budget'
        print(f"  ({i}, {i+p}) sizes {H.LV[a]}/{H.LV[b]}: conv {cv}; bfs join at +{B}: {bfs} ({time.time()-t0:.0f}s)", flush=True)
