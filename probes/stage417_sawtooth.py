# Stage 417/418: anatomy of a sawtooth stream. For the two sawtooth families found by stage417_decreasing.py, list the
# refill events of the running maximum (item index, peak size, countdown length) over K head steps, and show the
# items at the start of one countdown in rendered form (truncated), to see whether the countdown is a numeral.
import sys
import stage416_hc as H
from stage417_decreasing import parse
K = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
for s in ["S S S (S (S S)) (S (S S)) S", "S (S S S) S (S (S S) (S S))", "S (S (S S S)) S (S (S S) (S S))"]:
    H.reset(); t = parse(s)
    items = H.permanent_items(t, K); sz = [H.LV[c] for c in items]
    m = 0; ev = []
    for i, x in enumerate(sz):
        if x > m: m = x; ev.append((i, x))
    gaps = [ev[j][0] - ev[j - 1][0] for j in range(1, len(ev))]
    print(f"\n{s}: {len(items)} items in {K} steps; refill events (item, peak): {ev[-14:]}")
    print(f"  countdown lengths between refills: {gaps[-14:]}")
    peaks = [p for _, p in ev[-8:]]; print(f"  peak increments: {[peaks[j]-peaks[j-1] for j in range(1, len(peaks))]}")
    i0 = ev[-3][0]
    for i in range(i0 - 1, i0 + 4):
        r = H.show(items[i]); print(f"  item {i} (size {sz[i]}): {r[:150]}{'…' if len(r) > 150 else ''}")
