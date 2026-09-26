# Stage 398b: OVER-APPROXIMATE REACHABILITY of the latent push. State = list of spine arguments
# (terms over S, C, r, b). A move fires a call with head H ∈ {S,C} and callee either (i) any own
# closed program c ≤ K leaves prepended at the front, or (ii) the front item if it is a program
# (b-free). New list = args(callee) ++ [x, y] ++ rest with y = g x (S) or g (C). This lets the
# adversary choose callees freely, which over-approximates real runs (where later callees are
# the earlier callees' own arguments). If the pattern [f ∋ r program, g program ∌ r, x ∋ b ∌ r]
# under head S is unreachable here, it is unreachable in every real run.
import sys
from collections import deque
sys.setrecursionlimit(10000)
def app(a,b): return ('app',a,b)
def spine(t):
    args=[]
    while isinstance(t,tuple): args.append(t[2]); t=t[1]
    return t, args[::-1]
def has(t,v):
    if t==v: return True
    return isinstance(t,tuple) and (has(t[1],v) or has(t[2],v))
def head(t):
    while isinstance(t,tuple): t=t[1]
    return t
def program(e): return (not has(e,'b')) and head(e) in ('S','C')
def size(t): return 1 if not isinstance(t,tuple) else size(t[1])+size(t[2])
def render(t):
    if not isinstance(t,tuple): return t
    l=render(t[1]); r=render(t[2])
    return f"{l} ({r})" if isinstance(t[2],tuple) else f"{l} {r}"
memo={}
def gen(n):
    if n in memo: return memo[n]
    if n==1: res=['S','C']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
K=int(sys.argv[1]); MAXLEN=int(sys.argv[2]); MAXSIZE=int(sys.argv[3]); DEPTH=int(sys.argv[4])
own=[c for n in range(1,K+1) for c in gen(n)]
def is_pattern(H,lst):
    if H!='S' or len(lst)<3: return False
    f,g,x=lst[:3]
    return program(f) and has(f,'r') and program(g) and not has(g,'r') and has(x,'b') and not has(x,'r')
def fire(H,callee,lst):
    # lst = [g, x, rest...]
    if len(lst)<2: return None
    g,x=lst[0],lst[1]; rest=lst[2:]
    _,fa=spine(callee)
    y=app(g,x) if H=='S' else g
    new=fa+[x,y]+rest
    if len(new)>MAXLEN or any(size(e)>MAXSIZE for e in new): return None
    return tuple(new)
start=('r','b')
seen={start}; frontier=[start]; found=None
for d in range(DEPTH):
    nxt=[]
    for lst in frontier:
        L=list(lst)
        for H in ('S','C'):
            # (ii) front item as callee
            if L and program(L[0]):
                if is_pattern(H,L): found=(H,L); break
                n=fire(H,L[0],L[1:])
                if n is not None and n not in seen: seen.add(n); nxt.append(n)
            # (i) own callee prepended
            for c in own:
                L2=[c]+L
                if is_pattern(H,L2): found=(H,L2); break
                n=fire(H,c,L)
                if n is not None and n not in seen: seen.add(n); nxt.append(n)
            if found: break
        if found: break
    if found: break
    frontier=nxt
    print(f"depth {d+1}: {len(seen)} states", flush=True)
if found: print("LATENT PUSH REACHABLE:", found[0], [render(e) for e in found[1]])
else: print(f"no latent push within depth {DEPTH} (own callees ≤ {K} leaves, list ≤ {MAXLEN}, item ≤ {MAXSIZE}); states {len(seen)}")
