# n16 (1): Myhill-Nerode residual counts of finite approximants, N <= 12 leaves.
# Languages: WN (control: regular, Waldmann), HN (has a head normal form; head-normalisation capped -> judged NoHnf),
# and the joinability-class approximants of the largest non-WN classes (classes_N10.json).
# residual(s) = the set of one-hole contexts C (|C| <= k leaves besides the hole) with C[s] in L; count distinct
# residuals over all s with <= m leaves, as k grows. For a regular L of index n the count is <= n + 1 for every k.
import sys, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
from stage447_sep import S, parse, show, head_normalise, lo_reduce, is_nf, size
from lock import gen

N = int(sys.argv[1]); m = int(sys.argv[2])
H = '#'
def ctxs(k):
    """one-hole contexts with exactly k S-leaves"""
    if k == 0: return [H]
    out = []
    for i in range(0, k):
        for c in ctxs(i):
            for t in gen(k - i):
                out.append((c, t)); out.append((t, c))
    return out
def fill(c, s):
    if c == H: return s
    if c == S: return S
    if isinstance(c, tuple):
        return (fill(c[0], s), fill(c[1], s))
    return c
# fill must not descend into plain terms; contexts contain exactly one H, terms contain none -> fine but slow; ok.

def label_terms():
    wn, hn = {}, {}
    for n in range(1, N + 1):
        for t in gen(n):
            r, st = lo_reduce(t, 400, 3000)
            wn[t] = is_nf(r)
            h, _ = head_normalise(t, 1500, 20000)
            hn[t] = h is not None
    return wn, hn

def residual_counts(mem, label):
    res = []
    for k in range(0, N - m + 1):
        cs = [c for kk in range(0, k + 1) for c in ctxs(kk)]
        vecs = set()
        for nm in range(1, m + 1):
            for s in gen(nm):
                vecs.add(tuple(mem(fill(c, s)) for c in cs))
        res.append(len(vecs))
    return res

wn, hn = label_terms()
print('labels: terms', len(wn), 'WN', sum(wn.values()), 'HN', sum(hn.values()), flush=True)
print('WN residual counts by context size k=0..%d (s <= %d leaves):' % (N - m, m), residual_counts(lambda t: wn.get(t, False), None), flush=True)
print('HN residual counts:', residual_counts(lambda t: hn.get(t, False), None), flush=True)
if len(sys.argv) > 3:
    cl = json.load(open(sys.argv[3]))
    nw = sorted([c for c in cl if not c['wn']], key=lambda c: -len(c['members']))[:6]
    for c in nw:
        mem = set(parse(x) for x in c['members'])
        print('class', min(c['members'], key=len), '|K|=%d' % len(mem), 'residuals:', residual_counts(lambda t: t in mem, None), flush=True)
