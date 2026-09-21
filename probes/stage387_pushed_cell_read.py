# Stage 387d: reading a PUSHED cell. Pushed cells are necessarily `C a B'` (rest external when read).
# State formats: F1 = W B J...  (back word first)   F2 = W J B J... (junk slot first).
# Reading `C a B'` in F1 gives  a X B' Y ;  in F2 gives  a J B' X Y.   (X = back word, J,Y = junk)
# Reading a two-level cell `C (C a) B'` gives a B' X Y (F1b) / a B' J X Y (F2b): rest first.
# Search a over {S, C, p} (p = the production instruction marker, ≤1 use) for relaunches
#   head B' with the new back word (C p X) in slot 1 (F1 output) or slot 2 (F2 output),
#   all other slots being bare J / X / Y copies (dead), anything behind allowed if it is bare.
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
NEW=app(app('C','p'),'X')
BARE={'J','X','Y'}
res={('F1','slot1'):[],('F1','slot2'):[],('F2','slot1'):[],('F2','slot2'):[],('F1b','slot1'):[],('F1b','slot2'):[],('F2b','slot1'):[],('F2b','slot2'):[]}
total=0
for n in range(1,N+1):
    for a in gen(n):
        if count(a,'p')>1: continue
        total+=1
        for fmt,ext in (('F1',['X','B','Y']),('F2',['J','B','X','Y']),('F1b',['B','X','Y']),('F2b',['B','J','X','Y'])):
            t=build(a,ext)
            for _ in range(120):
                if size(t)>300: break
                h,args=spine(t)
                if h=='B':
                    for k in (0,1):
                        if len(args)>k and args[k]==NEW and all((x in BARE) for i,x in enumerate(args) if i!=k):
                            res[(fmt,'slot%d'%(k+1))].append((n,render(a),render(t)))
                    break
                u=lm(t)
                if u is None: break
                t=u
print(f"a ≤ {N} leaves over S,C,p: {total}")
for k,v in res.items():
    print(f"  {k}: {len(v)}")
    for h in v[:12]: print("      ",h)
