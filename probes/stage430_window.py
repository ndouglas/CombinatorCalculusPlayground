# Stage 430: the countdown count is the NUMBER OF PERMANENT ITEMS of a tower-headed descent, and the lazy node exposes
# only the first LZ_ITEMS of them. Prediction: with the default window (12 items, 120-step horizon) consecutive items of
# the 11-leaf sawtooth separate only once the count falls below the window; with a window of 40 items every pair
# separates. Args: K, BUD, WINDOW, HORIZON.
import sys
import stage416_hc as H
from stage417_decreasing import parse
K = int(sys.argv[1]); BUD = int(sys.argv[2])
t = parse("S S S (S (S S)) (S (S S)) S"); items = H.permanent_items(t, K)
print(f"{len(items)} items in {K} steps; refill at 600 (count 33), countdown to 634")
for W, HZ in ((12, 120), (40, 400)):
    H.LZ_ITEMS, H.LZ_HORIZON = W, HZ
    print(f"window {W} items, horizon {HZ} head steps (budget {BUD}):", flush=True)
    for i in (601, 610, 615, 618, 619, 620, 621, 622, 623, 625, 630, 633):
        for p in (1, 2):
            r = H.lazy_compare(items[i], items[i + p], BUD)
            print(f"  ({i}, {i + p}) counts ({633 - i}, {633 - i - p}): {r}", flush=True)
