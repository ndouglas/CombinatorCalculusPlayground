# f6: what are the non-round y? symbolic profile of y v0 v1 per stage435 class, plus a concrete NoHnf heuristic of F(3,2,y).
import sys, collections, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage435_wbase as W
import stage434_certs as C
import stage433_engine2 as E
import stage416_hc as H
from stage417_decreasing import parse

N = int(sys.argv[1]); LIM = 400
def occurs(t, a):
    if isinstance(t, tuple): return occurs(t[1], a) or occurs(t[2], a)
    return t == a
def size(t):
    st=[t]; n=0
    while st:
        x=st.pop(); n+=1
        if n>5000: return n
        if isinstance(x, tuple): st.append(x[1]); st.append(x[2])
    return n
def sym_profile(ystr):
    big = False
    t = C.sym_app(C.sym_parse(ystr), 'v0', 'v1')
    for k in range(LIM + 1):
        h, a = C.sym_spine(t)
        if h != 'S': break
        t2 = C.sym_head_step(t)
        if t2 is None: break
        t = t2
        if k % 20 == 0 and size(t) > 4000: big = True; break
    h, a = C.sym_spine(t)
    k = next((i for i, x in enumerate(a) if occurs(x, 'v0') or occurs(x, 'v1')), len(a))
    cargo = 'closedop' if (h == 'S' and k >= 3) else 'open'
    tail_v0v1 = len(a) >= 2 and a[-2] == 'v0' and a[-1] == 'v1'
    tail_v1 = len(a) >= 1 and a[-1] == 'v1'
    return dict(cargo=cargo, big=big, head=h, nargs=len(a), tail_v0v1=tail_v0v1, tail_v1=tail_v1, v0=occurs(t, 'v0'), v1=occurs(t, 'v1'))

def concrete(ystr, steps=1500):
    H.reset()
    y = parse(ystr)
    # F(3,2,y) built by stage433_engine2.F on hash-consed terms
    t = E.F(3, 2, y)
    minsp = 99
    for i in range(steps):
        sp = H.spine(t)
        if len(sp) <= 2: return ('hnf', i)
        if i > 200: minsp = min(minsp, len(sp))
        t2 = H.head_step(t)
        if t2 is None: return ('hnf?', i)
        t = t2
        if False: return ('big', i)
    return ('div', minsp)

H.freeze()
tally = collections.Counter(); prof = collections.Counter(); conc = collections.Counter(); ex = {}
for n in range(1, N + 1):
    for y in W.terms(n):
        c = W.classify(y)
        tally[(n, c)] += 1
        if c in ('round:limit', 'round:Whead', 'slots:noH', 'round:hnf', 'slots:noW'):
            p = sym_profile(y)
            key = (c, p['head'], 'tail_v0v1' if p['tail_v0v1'] else ('tail_v1' if p['tail_v1'] else 'other'), 'v0' if p['v0'] else 'no_v0', 'BIG' if p['big'] else '', p['cargo'])
            prof[key] += 1; ex.setdefault(key, y)
            if n <= int(sys.argv[2]):
                try: r = concrete(y)
                except H.BudgetExceeded: r = ('budget',)
                conc[(c, key[2], r[0])] += 1
                ex.setdefault((c, key[2], r[0]), y)
print("CLASS TALLY"); [print(' ', k, v) for k, v in sorted(tally.items())]
print("SYMBOLIC PROFILE (class, final head after <=400 sym head steps, bottom, v0 present)")
for k, v in sorted(prof.items(), key=lambda kv: -kv[1]): print(f"  {v:6d} {k}  e.g. {ex[k]}")
print("CONCRETE F(3,2,y) 1500 head steps (class, bottom, verdict)")
for k, v in sorted(conc.items(), key=lambda kv: -kv[1]): print(f"  {v:6d} {k}  e.g. {ex[k]}")
