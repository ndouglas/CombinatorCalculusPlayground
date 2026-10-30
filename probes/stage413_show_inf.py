import sys
from stage412_conv_probe import S, terms, spine, head_step, show, leaves
from stage413_inf import nf, hnf, head_items, permanent_items
def desc(t):
    n = nf(t)
    if n is not None: return "nf:" + show(n)
    h = hnf(t)
    if h is not None: return "hnf:" + show(h)
    return "NOHNF:" + show(t)
allt = [t for n in range(1, 9) for t in terms(n)]
nohnf = [t for t in allt if nf(t) is None and hnf(t) is None]
for t in nohnf[:6]:
    items = permanent_items(t, 160)
    print(show(t), "->", len(items), "permanent items (bottom first):")
    for c in items[:14]: print("     ", desc(c))
