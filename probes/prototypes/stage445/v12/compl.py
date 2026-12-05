# Tree-automata completion for CL(S) over pure S-terms, states = abstract values; tries to separate t1 and t2.
import sys, pickle
from sk import *
import os
if os.environ.get('PAIR'):
    import sk
    a_, b_ = os.environ['PAIR'].split('|'); T1 = parse(a_); T2 = parse(b_)
K = int(sys.argv[1]); MAXST = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
# exact tags: subterms of twin1, twin2
def subterms(t, acc):
    acc.add(t)
    if not isinstance(t, str): subterms(t[0], acc); subterms(t[1], acc)
    return acc
EX = subterms(TW1, set()) | subterms(TW2, set())
def cut(tr, k):
    if k == 0: return '*'
    if isinstance(tr, str): return tr
    return (cut(tr[0], k - 1), cut(tr[1], k - 1))
def leafval():
    return ('S', 'S', False, False)  # (tag, trunc, flagU1, flagU2)
def appval(p, q):
    tp, trp, f1p, f2p = p; tq, trq, f1q, f2q = q
    tag = None
    if tp is not None and tq is not None:
        c = A(tp, tq)
        if c in EX: tag = c
    if tag == TW1: tr = 'T1'
    elif tag == TW2: tr = 'T2'
    else:
        tr = cut((trp, trq), K)
    f1 = f1q or (f1p and tp != TW1) or tag == TW1
    f2 = f2q or (f2p and tp != TW2) or tag == TW2
    return (tag, tr, f1, f2)
# Δ: dict (p,q) -> set(r); rev: r -> set((p,q))
D = {}; R = {}
states = set()
def addT(p, q, r):
    s = D.setdefault((p, q), set())
    if r in s: return False
    s.add(r); R.setdefault(r, set()).add((p, q)); states.update((p, q, r)); return True
def val(t):
    if isinstance(t, str): return leafval()
    p = val(t[0]); q = val(t[1]); r = appval(p, q); addT(p, q, r); return r
q1 = val(T1); q2 = val(T2)
SV = leafval()
def natural(p, q):
    s = D.get((p, q))
    if s: return s
    global changed
    r = appval(p, q); addT(p, q, r); changed = True; return D[(p, q)]
changed = True; it = 0
while changed:
    changed = False; it += 1
    for q in list(R.keys()):
        for (p1, qz) in list(R.get(q, ())):
            for (p2, qy) in list(R.get(p1, ())):
                for (p3, qx) in list(R.get(p2, ())):
                    if p3 != SV: continue
                    r1s = natural(qx, qz); r2s = natural(qy, qz)
                    if any(q in D.get((a, b), ()) for a in r1s for b in r2s): continue
                    a = next(iter(sorted(r1s, key=repr))); b = next(iter(sorted(r2s, key=repr)))
                    addT(a, b, q); changed = True
    print('iter', it, 'states', len(states), 'transitions', sum(len(v) for v in D.values()), flush=True)
    if len(states) > MAXST: print('state cap'); break
# product reachability
reach = {(SV, SV)}
byfirst = {}
changed = True
while changed:
    changed = False
    lst = list(reach)
    for (a, a2) in lst:
        for (b, b2) in lst:
            for r in D.get((a, b), ()):
                for r2 in D.get((a2, b2), ()):
                    if (r, r2) not in reach: reach.add((r, r2)); changed = True
print('pairs reachable', len(reach), 'q1&q2 intersect:', (q1, q2) in reach)
pickle.dump({'D': D, 'q1': q1, 'q2': q2, 'K': K}, open(os.environ.get('OUT','aut_K%d.pkl' % K), 'wb'))
