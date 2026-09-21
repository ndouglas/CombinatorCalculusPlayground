# Stage 387b: cells Q[x] over {S,C,x,a} (one x, ≤1 a; a = the pushed symbol marker) with
#   Q[x] (C Q[x]) y  ->*  x (C x) (C a y) J...     (a cell `C a ·` pushed ONTO the back word y),
# J free of x. Also report  x (C x) y' J  with y' any context around y containing a.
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
def ctx(t,a,hole='_'):
    if t==a: return hole
    if not isinstance(t,tuple): return t
    return app(ctx(t[1],a,hole),ctx(t[2],a,hole))
memo={}
def gen(n):
    if n in memo: return memo[n]
    if n==1: res=['S','C','x','a']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
N=int(sys.argv[1])
exact=[]; loose=[]; total=0
TARGET=app(app('C','a'),'y')
for n in range(1,N+1):
    for Q in gen(n):
        if count(Q,'x')!=1 or count(Q,'a')>1: continue
        total+=1
        t=build(Q,[app('C',Q),'y'])
        for _ in range(120):
            if size(t)>400: break
            h,args=spine(t)
            if h=='x' and len(args)>=2 and args[0]==app('C','x') and all(count(b,'x')==0 for b in args[1:]):
                if args[1]==TARGET: exact.append((n,render(Q),render(t))); break
                if count(args[1],'y')==1 and count(args[1],'a')==1 and args[1]!='y':
                    loose.append((n,render(Q),render(ctx(args[1],'y')),render(t))); break
            u=lm(t)
            if u is None: break
            t=u
print(f"Q ≤ {N} leaves over S,C,x,a: {total} cells; EXACT push C a y: {len(exact)}; other contexts around y containing a: {len(loose)}")
for p in exact[:40]: print("  EXACT",p)
for p in loose[:40]: print("  LOOSE",p)
