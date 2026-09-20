# One-step pusher search: heads H over {S,C} (≤ N leaves) such that after a σ₁ dispatch
#   H b r V   ->*   r X Y (C C V) J...     (or  r X Y (C (C C V)) J...)
# with markers b (partner), r (word), V (back stack) inert; X, Y must not contain r or V.
import sys
sys.setrecursionlimit(10000)
def app(a,b): return ('app',a,b)
def spine(t):
    args=[]
    while isinstance(t,tuple): args.append(t[2]); t=t[1]
    return t, args[::-1]
def build(h,args):
    for a in args: h=app(h,a)
    return h
def lm(t):
    h,args=spine(t)
    if h=='S' and len(args)>=3:
        f,g,x=args[:3]; return build(app(app(f,x),app(g,x)),args[3:])
    if h=='C' and len(args)>=3:
        x,y,z=args[:3]; return build(app(app(x,z),y),args[3:])
    if isinstance(t,tuple):
        u=lm(t[1])
        if u is not None: return app(u,t[2])
        u=lm(t[2])
        if u is not None: return app(t[1],u)
    return None
def size(t): return 1 if not isinstance(t,tuple) else size(t[1])+size(t[2])
def count(t,a): return (1 if t==a else 0) if not isinstance(t,tuple) else count(t[1],a)+count(t[2],a)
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
CELL1=app(app('C','C'),'V'); CELL2=app('C',CELL1)
N=int(sys.argv[1])
hits=[]; total=0
for n in range(1,N+1):
    for H in gen(n):
        total+=1
        t=build(H,['b','r','V'])
        seen=0
        for _ in range(80):
            if size(t)>400: break
            h,args=spine(t)
            if h=='r' and len(args)>=3 and args[2] in (CELL1,CELL2) and count(args[0],'r')==0 and count(args[1],'r')==0 and count(args[0],'V')==0 and count(args[1],'V')==0:
                hits.append((n,render(H),render(t))); break
            u=lm(t)
            if u is None: break
            t=u
print(f"heads ≤ {N} leaves: {total}; one-step pushers H b r V ->* r X Y cell(V) ...: {len(hits)}")
for h in hits[:60]: print("  ",h)
