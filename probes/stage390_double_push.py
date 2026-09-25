# Stage 390: can ONE read push TWO cells? (a refuter of C25). A pushed structure `g B` with
# g = C (C a) P (a frozen three-argument C, payload P) becomes the top of the read word; read in F1
# with back word Y:   g B Y  ->*  B ... (C (C p) (C (C q) Y)) ...   two cells over Y, other slots bare.
# a ranges over small instructions, P over terms ≤ M leaves in {S, C, p, q} (p, q once each).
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
    if n==1: res=['S','C','p','q']
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i):
                for r in gen(n-i):
                    res.append(app(l,r))
    memo[n]=res; return res
M=int(sys.argv[1])
TWO=app(app('C',app('C','p')),app(app('C',app('C','q')),'Y'))
BARE={'B','Y'}
heads=[]
for n in range(1,5):
    for a in gen(n):
        if count(a,'p')+count(a,'q')==0: heads.append(a)
hits=[]; total=0
for n in range(1,M+1):
    for P in gen(n):
        if count(P,'p')>1 or count(P,'q')>1: continue
        for a in heads:
            g=app(app('C',app('C',a)),P)
            if count(g,'p')!=1 or count(g,'q')!=1: continue
            total+=1
            t=build(g,['B','Y'])
            for _ in range(100):
                if size(t)>300: break
                h,args=spine(t)
                if h=='B':
                    if any(x==TWO for x in args) and all((x in BARE or x==TWO) for x in args):
                        hits.append((render(g),render(t)))
                    break
                u=lm(t)
                if u is None: break
                t=u
print(f"frozen pushed structures g = C (C a) P, a ≤ 4 leaves, P ≤ {M} leaves: {total}; reads yielding TWO cells over Y: {len(hits)}")
for h in hits[:20]: print("  ",h)
