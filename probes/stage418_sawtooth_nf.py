# Stage 418: do the sawtooth items normalize? Raise the LO caps for the first family's items only.
import sys
import stage416_hc as H
from stage417_decreasing import parse
H.NF_STEPS, H.NF_SIZE = 200000, 20000
s = "S S S (S (S S)) (S (S S)) S"
H.reset(); t = parse(s); items = H.permanent_items(t, 2000)
print(f"{s}: {len(items)} items; caps {H.NF_STEPS} steps / {H.NF_SIZE} leaves", flush=True)
for i in list(range(0, 12)) + list(range(len(items) - 6, len(items))):
    c = items[i]; n = H.nf(c)
    print(f"  item {i} size {H.LV[c]}: " + ("NF size %d" % H.LV[n] if n is not None else "no nf within caps"), flush=True)
