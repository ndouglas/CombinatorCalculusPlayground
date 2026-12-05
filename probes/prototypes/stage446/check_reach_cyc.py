# fill-world head-cycle check (both twins) on the split heads E of the first N reachable peel nodes
import sys
from collections import deque, Counter
from grammar import *
N = int(sys.argv[1]); CYC = int(sys.argv[2])
TW = {1: parse(TW1s), 2: parse(TW2s)}
BLK = {i: {subst(Q(j), 'Y', TW[i]): j for j in range(80)} for i in (1, 2)}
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
D0 = heads(parse(CYs), 5); q = deque([D0]); seen = set(); n = 0; gaps = Counter(); bad = 0; maxj = 0
while q and n < N:
    D = q.popleft()
    if D in seen: continue
    seen.add(D); n += 1
    cs, k, D2, kind, data = peel(D)
    if kind == 'J': continue
    if kind == 'hnf': q.extend(data); continue
    E, c = data; q.extend([E, c])
    for i in (1, 2):
        t = subst(E, 'Y', TW[i]); gap = 0; mg = 0; hits = 0
        for st in range(CYC * 12):
            if len(spine(t)[1]) < 3: bad += 1; print('HNF', i, AB.show(E)); break
            if P_f(t, BLK[i]): hits += 1; mg = max(mg, gap); gap = 0
            else: gap += 1
            if hits >= CYC: break
            t = head_step(t)
        if hits < CYC: bad += 1; print('few hits', i, hits, AB.show(E, 150))
        gaps[(i, mg)] += 1
print('reachable nodes', n, 'bad', bad, sorted(gaps.items()))
