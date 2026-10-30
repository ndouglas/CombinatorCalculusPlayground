# Stage 413: head sequences of root-active S-terms — spine lengths, item provenance, growth.
import sys
from stage412_conv_probe import S, terms, normalizes, spine, unspine, head_step, hnf, show, leaves
def root_active(t, cap=400):
    return hnf(t, cap) is None
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    ra = [t for t in allt if root_active(t)]
    print(f"root-active terms <= {N} leaves: {len(ra)}")
    for t in ra[:12]:
        seq = []; u = t
        for k in range(K):
            a = spine(u); seq.append(len(a)); u = head_step(u)
        print(f"{show(t)}: spine lengths {seq}")
    # distribution of liminf-ish (min over steps 50..200) spine length
    from collections import Counter
    c = Counter()
    for t in ra:
        u = t; mins = 99
        for k in range(200):
            if k >= 50: mins = min(mins, len(spine(u)))
            u = head_step(u)
        c[mins] += 1
    print("min spine length over head steps 50..200:", sorted(c.items()))
