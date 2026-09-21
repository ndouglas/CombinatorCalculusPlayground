# Stage 387: can a MILL LAYER carry a push? The mill reads a word with an exact copy as baggage:
#   L x (C (L x)) y  ->6  x (C x) y        (L x = C C (C x), y untouched)
# Search instruction cells Q[x] (one-hole contexts over {S,C}, x,y inert markers) with
#   Q[x] (C Q[x]) y  ->*  x (C x) y' J...   where y' contains y exactly once (the push), any junk J.
# Also report the no-op layers (y' = y) and their junk.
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
    if n==1: res=['S','C','x']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
N=int(sys.argv[1])
pushes=[]; noops=[]; inserts=[]; total=0
for n in range(1,N+1):
    for cell in gen(n):
        if count(cell,'x')!=1: continue
        Q=cell
        total+=1
        t=build(cell,[app('C',cell),'y'])
        for _ in range(120):
            if size(t)>400: break
            h,args=spine(t)
            if h=='x' and len(args)>=2 and args[0]==app('C','x') and count(args[1],'y')==1 and all(count(a,'x')==0 for a in args[1:]):
                yp=args[1]
                if yp=='y': noops.append((n,render(Q),render(t)))
                else: pushes.append((n,render(Q),render(ctx(yp,'y')),render(t)))
                break
            # INSERTION push: x (C x) A y ... with A free of x, y (an item inserted in front of y)
            if h=='x' and len(args)>=3 and args[0]==app('C','x') and count(args[1],'x')==0 and count(args[1],'y')==0 and args[2]=='y':
                inserts.append((n,render(Q),render(args[1]),render(t))); break
            u=lm(t)
            if u is None: break
            t=u
print(f"Q ≤ {N} leaves: {total} cells; PUSHING layers: {len(pushes)}; INSERTING layers: {len(inserts)}; no-op layers: {len(noops)}")
for p in inserts[:40]: print("  INSERT",p)
for p in pushes[:60]: print("  PUSH",p)
for p in noops[:30]: print("  NOOP",p)
