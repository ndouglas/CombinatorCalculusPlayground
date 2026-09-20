# Template pusher search: heads Y over {S,C} (≤ N leaves) such that, with inert markers
#   Z (instruction template carried by the popped cell), b (arm), r (front word), V (back stack),
#   Y Z b r V  ->*  r X1 .. Xk (C Z V) J...    with k ≤ 2 and no r, V inside the X's.
# (a σ-cell `C Z ·` pushed onto V, the word relaunched; twin V may trail as junk)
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
CELL=app(app('C','Z'),'V')
N=int(sys.argv[1]); K=int(sys.argv[2]) if len(sys.argv)>2 else 2
hits=[]; total=0
for n in range(1,N+1):
    for Y in gen(n):
        total+=1
        t=build(Y,['Z','b','r','V'])
        for _ in range(100):
            if size(t)>300: break
            h,args=spine(t)
            if h=='r':
                for k in range(0,K+1):
                    if len(args)>k and args[k]==CELL and all(count(a,'r')==0 and count(a,'V')==0 for a in args[:k]):
                        hits.append((n,render(Y),render(t))); break
                else:
                    u=lm(t)
                    if u is None: break
                    t=u; continue
                break
            u=lm(t)
            if u is None: break
            t=u
print(f"heads Y ≤ {N} leaves: {total}; template pushers Y Z b r V ->* r X.. (C Z V) ..: {len(hits)}")
for h in hits[:80]: print("  ",h)
