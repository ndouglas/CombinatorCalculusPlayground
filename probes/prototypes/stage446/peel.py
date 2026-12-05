# Syntactic peel on marked terms (delta world). Blocks Q_j are recognised as atoms.
import sys
from collections import Counter, deque
from tk import *
QMAX = 400
AB = Abbr(QMAX)
QIDX = {q: i for i, q in enumerate(AB.Q)}
T = AB.T
def bspine(t):
    """spine with blocks as atoms: (head, args), head is 'S','Y',('Q',j) or other atom term"""
    args = []
    while True:
        if t in QIDX: h = ('Q', QIDX[t]); break
        if isinstance(t, str): h = t; break
        args.append(t[1]); t = t[0]
    return h, args[::-1]
def qhs(t):
    """QH*: Q-headed chain ending in a bare block"""
    while True:
        h, a = bspine(t)
        if not (isinstance(h, tuple)): return False
        if not a: return True
        t = a[0]
def Qof(j): return AB.Q[j]
def mkQ(j, args): return mk(Qof(j), args)
log = Counter()
def peel(D, smode_cap=40):
    """returns (kind, steps, data, note).  kind: 'J' | 'hnf' (args) | 'split' (E, c, nohnf-reason)"""
    if unapplied(D) == 0: return ('J', 0, None, '')
    t = D; steps = 0; trail = []
    for _ in range(smode_cap):
        h, a = bspine(t)
        if h == 'S':
            if len(a) <= 2: return ('hnf', steps, a, '/'.join(trail))
            trail.append('S%d' % len(a))
            t = head_step(t); steps += 1; continue
        if h == 'Y':
            if not a: return ('FAIL-bareY', steps, None, '')
            u = a[0]
            # NoHnf(Y u ...) needs u = T x c with x in QH*
            hu, au = bspine(u)
            okY = (hu == 'S' and len(au) == 3 and au[0] == ('S','S') and qhs(au[1])) or False
            if len(a) >= 2:
                return ('split', steps, (mk('Y', a[:-1]), a[-1]), 'Y%d%s' % (len(a), '' if okY else '!'))
            trail.append('Y1'); t = head_step(t); steps += 1; continue
        if isinstance(h, tuple):
            j = h[1]
            if not a: return ('FAIL-bareQ', steps, None, '')
            if not qhs(a[0]): return ('FAIL-notQH', steps, None, AB.show(t, 120))
            if len(a) >= 3 or (j == 0 and len(a) >= 2):
                return ('split', steps, (mkQ(j, a[:-1]), a[-1]), 'Q%d,%d' % (min(j,1), len(a)))
            if j >= 1 and len(a) == 1:
                x = a[0]; q = mkQ(j-1, [x])
                return ('hnf', steps + 2, [q, A(x, q)], '/'.join(trail + ['Qhnf']))
            if j >= 1 and len(a) == 2:
                x, r = a; q = mkQ(j-1, [x])
                t = A(A(q, r), A(A(x, q), r)); steps += 3; trail.append('Qj2'); continue
            if j == 0 and len(a) == 1:
                for _ in range(4): t = head_step(t)
                steps += 4; trail.append('Q0_1'); continue
        return ('FAIL-head', steps, None, str(h)[:40])
    return ('FAIL-cap', steps, None, '/'.join(trail[-10:]))
if __name__ == '__main__':
    DEPTH = int(sys.argv[1]); BUDGET = int(sys.argv[2])
    root = parse(CYs)
    # the root's first five steps are special (B bare): C[Y] ->5 Y (Q0 Q1) (Q1 (Q0 Q1))
    t = root
    for _ in range(5): t = head_step(t)
    print('root after 5:', AB.show(t))
    q = deque([(t, 1)]); seen = set(); kinds = Counter(); notes = Counter(); maxd = 0; maxsteps = 0; maxj = 0
    n = 0
    while q and n < BUDGET:
        D, d = q.popleft()
        if D in seen: continue
        seen.add(D); n += 1
        r = peel(D)
        kinds[r[0]] += 1; notes[(r[0], r[3])] += 1; maxd = max(maxd, d); maxsteps = max(maxsteps, r[1])
        if r[0].startswith('FAIL'):
            print('FAIL', r, AB.show(D, 200)); continue
        if r[0] == 'J': continue
        kids = r[2] if r[0] == 'hnf' else list(r[2])
        for k in kids:
            for x in [k]:
                pass
            q.append((k, d + 1))
    print('nodes', n, 'maxdepth', maxd, 'maxsteps', maxsteps, dict(kinds))
    for k, c in sorted(notes.items(), key=lambda x: -x[1]): print(c, k)
