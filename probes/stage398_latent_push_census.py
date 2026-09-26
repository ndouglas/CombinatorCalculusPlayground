# Stage 398: CENSUS OF THE LATENT PUSH and of C25's kernel. Symbolic run of  a r b J...  with r, b
# opaque variables (they never fire), a a closed instruction over {S,C}, J extra opaque junk vars.
# The forced march: the head-spine call fires while the head is an atom with ≥ 3 args; a call
# whose callee contains b (data callee) ends the run (forbidden); a call whose callee is r-headed
# is the RELAUNCH: record whether the rest's first argument is GROWN (program head over b, r-free).
# Also record whether the LATENT PUSH pattern  [f ∋ r program, g program ∌ r, x ∋ b ∌ r]  ever
# heads the spine. Any grown relaunch refutes C25's kernel; any latent push refutes NoLatentPush.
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
def has(t,v):
    if t==v: return True
    return isinstance(t,tuple) and (has(t[1],v) or has(t[2],v))
def head(t):
    while isinstance(t,tuple): t=t[1]
    return t
def program(e): return (not has(e,'b')) and head(e) in ('S','C')
def grown(e): return has(e,'b') and not has(e,'r') and head(e) in ('S','C')
def size(t): return 1 if not isinstance(t,tuple) else size(t[1])+size(t[2])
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
def run(t, maxsteps=60, maxsize=400):
    """returns (outcome, info). outcome in: latentpush, grown_relaunch, ok_relaunch, data_callee, stuck, timeout, blowup"""
    for step in range(maxsteps):
        if size(t)>maxsize: return ('blowup',None)
        h,args=spine(t)
        if h not in ('S','C') or len(args)<3:
            return ('stuck',None)
        f,g,x=args[0],args[1],args[2]
        # latent push check (pattern at the front for an S-head)
        if h=='S' and program(f) and has(f,'r') and program(g) and not has(g,'r') and has(x,'b') and not has(x,'r'):
            return ('latentpush',render(t))
        if has(f,'b'): return ('data_callee',None)
        if head(f)=='r':
            # relaunch: new head r; first argument = first of args(f) ++ [x, ...]
            fh,fargs=spine(f)
            first = fargs[0] if fargs else x
            if grown(first): return ('grown_relaunch',render(t))
            return ('ok_relaunch',None)
        if h=='S': t=build(app(app(f,x),app(g,x)),args[3:])
        else: t=build(app(app(f,x),g),args[3:])
    return ('timeout',None)
N=int(sys.argv[1]); J=int(sys.argv[2]) if len(sys.argv)>2 else 0
junk=['j%d'%i for i in range(J)]
counts={}; examples={}
total=0
for n in range(1,N+1):
    for a in gen(n):
        total+=1
        out,info=run(build(a,['r','b']+junk))
        counts[out]=counts.get(out,0)+1
        if info and out not in examples: examples[out]=(render(a),info)
print(f"instructions a ≤ {N} leaves, {J} junk vars: {total} runs")
for k in sorted(counts): print(f"  {k}: {counts[k]}")
for k,v in examples.items(): print("  EXAMPLE",k,v)
