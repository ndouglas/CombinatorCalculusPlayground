# (B) random Good terms (large Q indices, random arities): peel chains, children Good, split heads in P.
# (C) fill-world head cycle for P (both twins): every P-state reaches a P-state in <= 12 head steps, spine >= 3 throughout.
import sys, random
from collections import Counter
from grammar import *
N = int(sys.argv[1]); CYC = int(sys.argv[2]); seed = int(sys.argv[3]); QR = int(sys.argv[4]); CEVERY = int(sys.argv[5])
rng = random.Random(seed)
def rpure(k):
    if k <= 1 or rng.random() < 0.3: return S
    i = rng.randint(1, k - 1); return A(rpure(i), rpure(k - i))
def rj():   # J leaf: pure, or with an applied Y
    t = rpure(rng.randint(1, 6))
    if rng.random() < 0.3: t = A(A('Y', rpure(rng.randint(1, 4))), t)
    return t
def gqh(d):
    if d <= 0 or rng.random() < 0.5: return Q(0 if rng.random() < 0.25 else rng.randint(0, QR))
    return ggq(d - 1)
def ggq(d):
    t = A(Q(0 if rng.random() < 0.25 else rng.randint(0, QR)), gqh(d - 1))
    for _ in range(rng.choice([0, 0, 1, 1, 2, 3])): t = A(t, ggood(d - 1))
    return t
def gyact(d):
    if rng.random() < 0.6: return ggq(d - 1)
    return A(A(T, ggq(d - 1)), ggq(d - 1))
def ggood(d):
    if d <= 0: return rj()
    r = rng.random()
    if r < 0.15: return rj()
    if r < 0.3: return mk(S, [ggood(d - 1) for _ in range(rng.randint(0, 2))])
    if r < 0.65: return ggq(d)
    if r < 0.8:
        t = A(A(T, ggq(d - 1)), ggq(d - 1))
        for _ in range(rng.choice([0, 1, 2])): t = A(t, ggood(d - 1))
        return t
    t = A('Y', gyact(d))
    for _ in range(rng.choice([0, 1, 2])): t = A(t, ggood(d - 1))
    return t
FQ = {}
def fillQ(i, j):
    k = (i, j)
    if k not in FQ: FQ[k] = subst(Q(j), 'Y', parse(TW1s if i == 1 else TW2s))
    return FQ[k]
def fill(i, t): return subst(t, 'Y', parse(TW1s if i == 1 else TW2s))
BLK = None
def pspine(t, blk):
    args = []
    while True:
        if t in blk: return blk[t], args[::-1]
        if isinstance(t, str): return None, args[::-1]
        args.append(t[1]); t = t[0]
def qh_f(t, blk):
    while True:
        h, a = pspine(t, blk)
        if h is None: return False
        if not a: return True
        t = a[0]
def P_f(t, blk):
    h, a = pspine(t, blk)
    return h is not None and len(a) >= 1 and qh_f(a[0], blk) and (h == 0 or len(a) >= 2)
def cycle_check(i, E, blk):
    """from fill_i(E): run head steps; count P_f hits; spine>=3 at every step; max gap"""
    t = fill(i, E); gap = 0; maxgap = 0; hits = 0
    for step in range(CYC * 12):
        h, a = spine(t)
        if len(a) < 3: return ('HNF', step)
        if size(t) > 200000: break
        if P_f(t, blk): hits += 1; maxgap = max(maxgap, gap); gap = 0
        else: gap += 1
        if hits >= CYC: break
        t = head_step(t)
    return ('ok', hits, maxgap)
BLKS = {i: {fillQ(i, j): j for j in range(QMAX)} for i in (1, 2)}
import time; T0 = time.time()
cases = Counter(); bad = 0; gaps = Counter(); hitsmin = 10**9
for it in range(N):
    if it % 500 == 0: print('progress', it, bad, round(time.time() - T0), flush=True)
    D = ggood(rng.randint(1, 4))
    if not Good(D): bad += 1; print('GEN NOT GOOD', AB.show(D)); continue
    cs, k, D2, kind, data = peel(D); cases[cs] += 1
    if heads(D, k) != D2: bad += 1; print('CHAIN', cs, AB.show(D)); continue
    if kind == 'hnf':
        kids = data
        if D2 != mk(S, kids): bad += 1; print('HNF', cs)
    elif kind == 'split':
        E, c = data; kids = [E, c]
        if A(E, c) != D2: bad += 1
        if not Pform(E): bad += 1; print('E not P', cs, AB.show(E))
        if it % CEVERY == 0:
            for i in (1, 2):
                blk = BLKS[i]
                r = cycle_check(i, E, blk)
                if r[0] != 'ok': bad += 1; print('CYCLE FAIL', i, cs, r, AB.show(E))
                else: gaps[(i, r[2])] += 1; hitsmin = min(hitsmin, r[1])
    else: kids = []
    for kk in kids:
        if not Good(kk): bad += 1; print('CHILD NOT GOOD', cs, AB.show(kk))
print('samples', N, 'bad', bad, 'min P-hits per cycle run', hitsmin)
for k, c in sorted(cases.items()): print(' ', k, c)
print('max consecutive non-P head steps (twin, gap): count', sorted(gaps.items()))
