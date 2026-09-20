# Stage 386 design checks with inert markers: the DELIVERER and the ASSEMBLY fires.
import sys
sys.path.insert(0,'probes')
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
def render(t):
    if not isinstance(t,tuple): return t
    l=render(t[1]); r=render(t[2])
    return f"{l} ({r})" if isinstance(t[2],tuple) else f"{l} {r}"
def run(t,n=30):
    out=[render(t)]
    for _ in range(n):
        u=lm(t)
        if u is None: break
        t=u; out.append(render(t))
    return out
D=app(app('C','C'),'T')          # deliverer of T
Sf=app('S','f')
print("DELIVERER PAIR: C C T (C C T) (S f) ->* f T (T T):")
for s in run(build(D,[D,Sf])): print("   ",s)
print("ASSEMBLY: C S T p D' ->* p D' (T D'):")
for s in run(build(app('C','S'),['T','p','Dp'])): print("   ",s)
print("TRANSCRIBER RELAUNCH with junk as payload: C S (C (T D) j) r v A ->* r v (C (T D) j v) A:")
cell=app(app('C',app('T','D')),'j')
for s in run(build(app('C','S'),[cell,'r','v','A'])): print("   ",s)
print("WORD COPIER skeleton: C (C (S Z)) b r V ->* Z r (b r) V:")
for s in run(build(app('C',app('C',app('S','Z'))),['b','r','V'])): print("   ",s)

# --- Stage 386 verified primitives (markers: T instruction copy, p continuation, D deliverer C C T,
#     Phi = S (C (C S) p) (C C): the ASSEMBLER — one S-fire, no junk: Phi T -> p (C C T) (T (C C T))
Phi=app(app('S',app(app('C',app('C','S')),'p')),app('C','C'))
print("ASSEMBLER: Phi T X ->* p (C C T) (T (C C T)) X:")
for s in run(build(Phi,['T','X'])): print("   ",s)
# Body step 1: S (C C Phi) (C C) D ->* Phi T D  (deliver a bare T from the deliverer D, spare D behind)
B1=app(app('S',app(app('C','C'),'Phi')),app('C','C'))
print("DELIVER: S (C C Phi) (C C) (C C T) J ->* Phi T (C C T) J:")
for s in run(build(B1,[D,'J'])): print("   ",s)
# C-atom as payload resource: S f C X -> f X (C X) uses an EXTERNAL C as g when f = S f'':
print("WRAP with external C: S f'' C X ->* f'' X (C X):")
for s in run(build(app('S','f'),['C','X'])): print("   ",s)
print("C-atom refill: S f C C ->* f C (C C):")
for s in run(build(app('S','f'),['C','C'])): print("   ",s)
