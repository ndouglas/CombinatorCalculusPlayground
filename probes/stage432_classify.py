# Stage 432 (reconnaissance): classify the open sawtooths of rows 12-16 by engine. For every OPEN term of the deep
# examination outputs, head-reduce K steps, take the engine (the head reduct minus its permanent items) at every item
# boundary, and match it against the two-counter shape
#     E(k, b, y) = S L (T_k c) (T_b c) y   (countdown state, k < b)      R(b, y) = c' (T_b c) y   (refill state)
# where T is the tower with layer L in {S S (2-leaf), S (S S) (3-leaf)}, c is the tower core and y the trailing
# argument (any term); c' = c for the 2-leaf layer, c' = w = S (S (S S)) (S (S S)) for the 3-leaf layer (Theorem S).
# A term is an INSTANCE of (L, c, y) when, after its prefix, every item-boundary engine is E- or R-shaped for one
# (L, c, y) and the countdowns are consistent. Args: N W K then the deep-output files. Under poolguard.
import os, sys, re, collections
os.environ.setdefault('HC_NODE_BUDGET', '100000000')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poolguard import Pool
import stage416_hc as H
from stage417_decreasing import parse
from stage432_layer2_engine import engine_states
N = int(sys.argv[1]); W = int(sys.argv[2]); K = int(sys.argv[3]); FILES = sys.argv[4:]
SS = H.app(H.S, H.S); S_SS = H.app(H.S, SS)
LAYERS = {"SS": SS, "S(SS)": S_SS}

def peel(t, L):
    n = 0
    while t != H.S and H.L[t] == L:
        t = H.R[t]; n += 1
    return n, t

def match(sp):
    """sp = the engine's spine (arguments of its head S). (kind, layer name, core, y, k, b) or None"""
    if len(sp) != 4: return None
    for name, L in LAYERS.items():
        if sp[0] == H.R[L]:                                     # S L1 x z y with L = S L1: spine [L1, x, z, y]
            k, c1 = peel(sp[1], L); b, c2 = peel(sp[2], L)
            if c1 == c2 and b >= 1 and k < b: return ("E", name, c1, sp[3], k, b)
    if sp[0] == sp[1]:                                          # c' X y with c' = S a a: spine [a, a, X, y]
        core = H.app(H.app(H.S, sp[0]), sp[1])
        for name, L in LAYERS.items():
            b, c = peel(sp[2], L)
            if b >= 1 and c == core: return ("R", name, c, sp[3], None, b)
    return None

def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()

def exam(job):
    s, st, p = job
    try:
        H.reset(); t = parse(s)
        states = engine_states(t, K)
        ms = [match(eng_sp) for (_, _, _, eng_sp, _) in states]
        # states after the prefix: from the first match on
        first = next((i for i, m in enumerate(ms) if m), None)
        if first is None: return (s, st, p, "NONE", None, len(ms), 0, "")
        tail = ms[first:]
        keys = collections.Counter((m[1], H.show(m[2]), H.show(m[3])) for m in tail if m)
        matched = sum(keys.values()); unmatched = len(tail) - matched
        (layer, core, y), dom = keys.most_common(1)[0]
        # intermediate states of a round also sit at item boundaries (they do not match), and a few of them match the
        # E shape with a different trailing argument; an instance has one dominant key and a steady share of matches
        if dom >= 0.9 * matched and matched >= 0.25 * len(tail):
            seq = ",".join(f"{m[0]}{m[4] if m[4] is not None else ''}/{m[5]}" for m in tail if m and (m[1], H.show(m[2]), H.show(m[3])) == (layer, core, y))[:120]
            return (s, st, p, "INSTANCE", (layer, core, y), len(ms), f"{first},matched={matched}/{len(tail)},other={matched - dom}", seq)
        return (s, st, p, "MIXED", dict(keys), len(ms), unmatched, "")
    except H.BudgetExceeded as e: return (s, st, p, "BUDGET", None, 0, 0, str(e))

if __name__ == '__main__':
    jobs = []
    for f in FILES:
        for line in open(f):
            m = re.match(r"OPEN (.+?) \(s=(\d+), p=(\d+),", line)
            if m: jobs.append((m.group(1), int(m.group(2)), int(m.group(3))))
    print(f"{len(jobs)} open terms from {FILES}; K={K}", flush=True)
    tally = collections.Counter()
    with Pool(W, initializer=init, initargs=(N,)) as pl:
        for s, st, p, verdict, key, n, x, seq in pl.imap_unordered(exam, jobs, chunksize=1):
            print(f"{verdict} {s} (s={st}, p={p}) {key} states={n} {'prefix' if verdict == 'INSTANCE' else 'unmatched'}={x} {seq}", flush=True)
            tally[(verdict, p, key if verdict == "INSTANCE" else None)] += 1
    print("SUMMARY")
    for k, v in sorted(tally.items(), key=lambda kv: -kv[1]): print(f"  {v:5d}  {k}")
    print("done", flush=True)
