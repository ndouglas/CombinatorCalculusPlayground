import sys
from stage412_conv_probe import S, terms, spine, head_step, show, leaves
from stage413_inf import head_items
def engine_view(t, K=60, horizon=400):
    us = head_items(t, horizon)
    for k in range(0, K):
        st = spine(us[k])
        # permanent at time k: depth <= min future spine - 3
        m = min(len(spine(u)) for u in us[k:])
        q = max(m - 3, 0)
        eng = st[:len(st) - q] if q else st          # top-first list: engine = all but the bottom q
        print(f"k={k:2d} spine={len(st):2d} perm={q:2d} engine={len(eng)} items, sizes {[leaves(x) for x in eng]}")
t = eval(sys.argv[1]) if len(sys.argv) > 1 else ((((S, ((S, S), S)), S), ((S, S), S)))
print(show(t)); engine_view(t, 45)
