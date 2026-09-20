# Symbolic search: heads f (over C, S and markers r,y,w each once) such that `f V` (or `f V V'` etc.)
# leftmost-normalizes to  r w y  <cell over V>  <junk>  with the twin copy of V at position >= 4.
# Markers r,y,w,V are inert atoms. Terms: tuples ('app',a,b) or atom strings.
import itertools, sys
sys.setrecursionlimit(10000)
def app(a,b): return ('app',a,b)
def spine(t):
    args=[]
    while isinstance(t,tuple): args.append(t[2]); t=t[1]
    return t, args[::-1]
def build(h,args):
    t=h
    for a in args: t=app(t,a)
    return t
def lm(t):
    """leftmost-outermost step or None"""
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
def nf(t,fuel=60):
    for _ in range(fuel):
        u=lm(t)
        if u is None: return t
        t=u
    return None
def size(t): return 1 if not isinstance(t,tuple) else size(t[1])+size(t[2])
def count(t,a): return (1 if t==a else 0) if not isinstance(t,tuple) else count(t[1],a)+count(t[2],a)
def render(t):
    if not isinstance(t,tuple): return t
    l=render(t[1]); r=render(t[2])
    return f"{l} ({r})" if isinstance(t[2],tuple) else f"{l} {r}"
# enumerate terms over alphabet with markers used at most once each
def gen(n, alphabet, memo={}):
    key=(n,alphabet)
    if key in memo: return memo[key]
    if n==1: res=[a for a in alphabet]
    else:
        res=[]
        for i in range(1,n):
            for l in gen(i,alphabet):
                for r in gen(n-i,alphabet):
                    res.append(app(l,r))
    memo[key]=res
    return res
def ok_markers(t):
    return all(count(t,m)<=1 for m in ('r','y','w'))
CELLS=[app(app('C','C'),'V'), app('C',app(app('C','C'),'V'))]
hits=[]
alphabet=('S','C','r','y','w')
seen=0
for n in range(1,8):
    for f in gen(n,alphabet):
        if not ok_markers(f): continue
        if count(f,'r')!=1 or count(f,'y')!=1 or count(f,'w')!=1: continue
        t=app(f,'V')
        u=nf(t)
        if u is None: continue
        h,args=spine(u)
        if h!='r' or len(args)<3: continue
        if args[0]!='w' or args[1]!='y': continue
        cell=args[2]
        if cell in CELLS or (count(cell,'V')==1 and any(count(cell,'V')==1 and c!=cell and False for c in CELLS)):
            hits.append((n,render(f),render(u)))
        elif count(cell,'V')==1 and count(u,'V')>=2 and 'V' not in (args[0],args[1]):
            hits.append((n,render(f),render(u)))
print("heads f with f V ->* r w y <cell(V)> junk:", len(hits))
for h in hits[:40]: print("  ",h)
