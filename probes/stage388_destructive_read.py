# Stage 388b: DESTRUCTIVE READ of a pushed cell. Reading `C a B'` with items q… in front gives
#   a q B' R...   (q = top item, B' = rest).  Want:  B' q' q R...   — the cell's symbol pushed as a
# new item q' (own material) in front of the old items, the rest relaunched, nothing copied.
# Also the first read (no item yet):  a X B' Y  ->  B' q' X Y.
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
    if n==1: res=['S','C','p']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
N=int(sys.argv[1])
hitsA=[]; hitsB=[]; total=0
for n in range(1,N+1):
    for a in gen(n):
        if count(a,'p')!=1: continue
        total+=1
        # A: with an item in front:  a q B X  ->  B p' q X   where p' is any term containing p once and no markers
        t=build(a,['q','B','X'])
        for _ in range(80):
            if size(t)>200: break
            h,args=spine(t)
            if h=='B':
                if len(args)==3 and count(args[0],'p')==1 and count(args[0],'q')==0 and count(args[0],'B')==0 and count(args[0],'X')==0 and args[1]=='q' and args[2]=='X':
                    hitsA.append((n,render(a),render(t)))
                break
            u=lm(t)
            if u is None: break
            t=u
        # B: first read:  a X B Y  ->  B p' X Y
        t=build(a,['X','B','Y'])
        for _ in range(80):
            if size(t)>200: break
            h,args=spine(t)
            if h=='B':
                if len(args)==3 and count(args[0],'p')==1 and count(args[0],'X')==0 and count(args[0],'B')==0 and count(args[0],'Y')==0 and args[1]=='X' and args[2]=='Y':
                    hitsB.append((n,render(a),render(t)))
                break
            u=lm(t)
            if u is None: break
            t=u
print(f"a ≤ {N} leaves over S,C,p (p once): {total}; destructive reads with an item in front: {len(hitsA)}; first reads: {len(hitsB)}")
for h in hitsA[:15]: print("  A",h)
for h in hitsB[:15]: print("  B",h)
