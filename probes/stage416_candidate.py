# Stage 416: deep examination of a periodic-stream candidate. Args: term string, s, p, K, budget.
import sys, time, re
import stage416_hc as H
def T(s):
    toks = re.findall(r'[()]|S', s); pos = 0
    def parse():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == 'S': a = 0; pos += 1
            else:
                pos += 1; a = parse(); pos += 1
            t = a if t is None else H.app(t, a)
        return t
    return parse()
t = T(sys.argv[1]); s = int(sys.argv[2]); p = int(sys.argv[3]); K = int(sys.argv[4]); BUD = int(sys.argv[5])
assert H.show(t) == sys.argv[1]
items = H.permanent_items(t, K); n = len(items)
print(f"{sys.argv[1]}: {n} items at K={K}; sizes {[H.LV[c] for c in items]}", flush=True)
print("kinds:", ['N' if H.nf(c) is not None else ('H' if H.hnf(c) is not None else 'L') for c in items], flush=True)
bad = []
for i in range(s, n - p):
    r = H.lazy_compare(items[i], items[i + p], BUD)
    if r[0] != 'agree': bad.append((i, i + p, r))
print(f"lazy budget {BUD}: pairs (i, i+{p}) for i >= {s}: {n - p - s} checked, differing: {bad[:10]}", flush=True)
# certified convertibility of consecutive period-mates
cert = []
for i in range(s, min(s + 2 * p, n - p)):
    cert.append((i, H.conv(items[i], items[i + p], 24)))
print("conv certificates (i, i+p):", cert, flush=True)
# self-prefixing test for the engine above c_s (1-based: c_{s+1} is items[s])
res = H.self_prefix_test(t, K, s, p)
print("self-prefix test E_s ~ E_s c_{s+p} ... c_{s+1}:", res, flush=True)
