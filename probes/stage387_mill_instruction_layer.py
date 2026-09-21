# Stage 387c: INSTRUCTION LAYERS IN THE MILL FORMAT. A mill tower cell `C X (C M')` read with its
# shadow `C (C X (C M'))` and third word y gives  X sh m y  with sh = C (C X m), m = shadow of the
# rest (marker; in reality m Z W = C M' Z W -> M' W Z). Target: X sh m y ->* m (C a y) m J...
# — the shadow relaunches the rest as  M' (C M') (C a y) J  — with J anything (dead junk hoped).
# Search X over {S, C, a} (≤ N leaves, a used ≤ 1).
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
    if n==1: res=['S','C','a']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
N=int(sys.argv[1])
hits=[]; total=0; alt=[]
TARGET=app(app('C','a'),'y')
for n in range(1,N+1):
    for X in gen(n):
        if count(X,'a')>1: continue
        total+=1
        sh=app('C',app(app('C',X),'m'))
        t=build(X,[sh,'m','y'])
        for _ in range(150):
            if size(t)>400: break
            h,args=spine(t)
            if h=='m' and len(args)>=2 and args[0]==TARGET and args[1]=='m':
                hits.append((n,render(X),render(t))); break
            # alternative: the rest relaunched directly as  M' m (C a y) ...  cannot be seen (M' is inside m);
            # but accept  m m (C a y) ... too (would give M' (C a y) m — wrong order) for information:
            if h=='m' and len(args)>=2 and args[0]=='m' and args[1]==TARGET:
                alt.append((n,render(X),render(t))); break
            u=lm(t)
            if u is None: break
            t=u
print(f"X ≤ {N} leaves over S,C,a: {total}; layers with X sh m y ->* m (C a y) m ...: {len(hits)}; wrong-order variants: {len(alt)}")
for p in hits[:40]: print("  HIT",p)
for p in alt[:20]: print("  ALT",p)
