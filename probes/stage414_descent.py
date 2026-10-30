# Stage 414: DOES THE INF DESCENT DECREASE THE MINIMAL-REPRESENTATIVE SIZE?
# For a head-divergent class C with minimal size nu(C): for each member M, run head steps to the LAST root step
# (bottom becomes permanent), giving M ~ G c (G head-divergent, c the first permanent item). Look up the classes of G and
# c among enumerated terms (INF_4 key + lazy verification); nu(class) = min leaf count of an enumerated member, or None
# if no enumerated term has that INF. Report, per class, whether SOME member has nu(G) < nu(C) and nu(c) < nu(C).
import sys, itertools, time
from multiprocessing import Pool
from stage412_conv_probe import S, terms, spine, show, leaves, head_step
import stage413_inf as I
from stage413_lazy import lazy_compare
def inf4(t): return (t, I.INF(t, 4))
CLASSES = {}
def last_root_split(t, K=400):
    """(G, c) after the last root step within K head steps: t_k = S a b c (spine 3) -> a c (b c); return (a c, b c)."""
    u = t; last = None
    for _ in range(K):
        if len(spine(u)) == 3:
            a, b, c = spine(u); last = ((a, c), (b, c))
        u = head_step(u)
        if u is None: return None
    if last is None:
        sp = spine(t); return (t[0], t[1]) if len(sp) >= 4 else None    # bottom already permanent
    return last
def nu_of(x):
    key = I.INF(x, 4)
    if key not in CLASSES: return None
    cands = sorted(CLASSES[key], key=leaves)
    for m in cands:
        if lazy_compare(x, m, 300)[0] == 'agree': return leaves(m)
    return None
def analyse(args):
    key, ts = args
    nu = min(leaves(t) for t in ts)
    best = None
    for M in sorted(ts, key=leaves):
        sp = last_root_split(M)
        if sp is None: continue
        G, c = sp
        nG, nc = nu_of(G), nu_of(c)
        ok = nG is not None and nc is not None and nG < nu and nc < nu
        if best is None or ok: best = (ok, M, nG, nc)
        if ok: break
    return (nu, len(ts), best, ts[0])
def init(cl):
    global CLASSES; CLASSES = cl
if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2])
    allt = [t for n in range(1, N + 1) for t in terms(n)]
    with Pool(W) as p:
        divs = [t for t, n in zip(allt, p.map(I.nf, allt, chunksize=200)) if n is None]
        classes = {}
        for t, key in p.imap_unordered(inf4, divs, chunksize=20): classes.setdefault(key, []).append(t)
    spineclasses = [(k, v) for k, v in classes.items() if k[0] == 'L']
    print(f"<= {N}: {len(classes)} classes, {len(spineclasses)} head-divergent", flush=True)
    with Pool(W, initializer=init, initargs=(classes,)) as p:
        res = list(p.imap_unordered(analyse, spineclasses, chunksize=2))
    good = sum(1 for nu, n, best, t in res if best and best[0])
    print(f"classes where some member's descent lands in SMALLER classes (nu(G), nu(c) < nu(C)): {good} / {len(res)}")
    for nu, n, best, t in res:
        if not (best and best[0]):
            print(f"  FAIL nu={nu} size={n}: rep {show(t)} ; best found: {None if best is None else (best[2], best[3], show(best[1]))}")
