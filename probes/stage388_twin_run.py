# Stage 388: reading a pushed cell `C a B` WITH ITS SHADOW `C (C a B)` (mill-style turnover output
# `B (C B) Y`): the cell fires as  a sh B Y  with sh = C (C a B) the twin cell. The twin may run.
# Search a over {S,C,p} (≤ N leaves, p ≤ 1) for relaunches of B with the pushed word `C p Y`:
#   T1: head B, slot k ∈ {1,2} = C p Y, all other slots bare markers (B, Y)          [F-formats]
#   T2: head B, slot 1 = C B (new shadow), slot 2 = C p Y, rest bare                [mill format]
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
NEW=app(app('C','p'),'Y'); SH=app('C','B')
BARE={'B','Y'}
t1=[]; t2=[]; total=0
for n in range(1,N+1):
    for a in gen(n):
        if count(a,'p')>1: continue
        total+=1
        sh=app('C',app(app('C',a),'B'))
        t=build(a,[sh,'B','Y'])
        for _ in range(150):
            if size(t)>400: break
            h,args=spine(t)
            if h=='B' and len(args)>=2:
                if args[0]==SH and args[1]==NEW and all(x in BARE for x in args[2:]):
                    t2.append((n,render(a),render(t))); break
                for k in (0,1):
                    if len(args)>k and args[k]==NEW and all((x in BARE) for i,x in enumerate(args) if i!=k):
                        t1.append((n,render(a),'slot%d'%(k+1),render(t))); break
                break
            u=lm(t)
            if u is None: break
            t=u
print(f"a ≤ {N} leaves over S,C,p: {total}; T1 (relaunch B with C p Y, bare junk): {len(t1)}; T2 (mill format B (C B) (C p Y)): {len(t2)}")
for h in t1[:30]: print("  T1",h)
for h in t2[:30]: print("  T2",h)
