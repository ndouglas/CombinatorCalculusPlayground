# Stage 405: DESIGNING THE EQUALITY TESTER. Search closed {S,C} terms P, Q (|P| ≤ MAXP, |Q| ≤ MAXQ) with
#  (A) P Q (S P Q) has a normal form (leftmost-outermost, fuel 20000), and
#  (B) P (S P) z Q, z an OPAQUE variable, has a head reduction whose spine repeats as a PREFIX (a later state
#      is an earlier one applied to extra arguments): a sound head-divergence certificate for any z and any tail.
# Then N_d N_a N_d P Q ⟶^{6d} S N_{a−d} S P Q (triple countdown) halts via (A) at a = d and loops via (B) above.
# Usage: python3 probes/stage405_pq_search.py 6 5     (≈ 4 min; smallest hit P = S C C (C S C), Q = C (C C S))
# search closed {S,C} terms P, Q with
#  (A) P Q (S P Q) has a normal form (LO, fuel)
#  (B) P (S P) z Q (z opaque) has a head reduction whose spine repeats as a PREFIX: state_j = state_i applied
#      to extra args (sound head-divergence certificate for any tail), z never the head.
import sys
sys.setrecursionlimit(100000)
def app(a,b): return (a,b)
def spine(t):
    args=[]
    while isinstance(t,tuple): args.append(t[1]); t=t[0]
    return t,args[::-1]
def build(h,args):
    for a in args: h=(h,a)
    return h
def size(t): return 1 if not isinstance(t,tuple) else size(t[0])+size(t[1])
memo={}
def gen(n):
    if n in memo: return memo[n]
    r=['S','C'] if n==1 else [(l,rr) for i in range(1,n) for l in gen(i) for rr in gen(n-i)]
    memo[n]=r; return r
def headcert(t,maxn=300,cap=400):
    h,args=spine(t); hist=[]
    for n in range(maxn):
        if h not in ('S','C') or len(args)<3: return False
        # prefix check vs history
        for (h0,a0) in hist:
            if h0==h and len(a0)<=len(args) and args[:len(a0)]==a0: return n
        hist.append((h,list(args)))
        f,g,x=args[0],args[1],args[2]
        new=((f,x),(g,x)) if h=='S' else ((f,x),g)
        h,na=spine(new); args=na+args[3:]
        if sum(size(a) for a in args)>cap: return False
    return False
class B(Exception): pass
def nf(t,fuel):
    h=t; args=[]
    while True:
        while isinstance(h,tuple): args.append(h[1]); h=h[0]
        if h in ('S','C') and len(args)>=3:
            f=args.pop(); g=args.pop(); x=args.pop(); fuel[0]-=1
            if fuel[0]<0: raise B()
            h=((f,x),(g,x)) if h=='S' else ((f,x),g); continue
        break
    r=h
    for a in reversed(args): r=(r,nf(a,fuel))
    return r
def show(t):
    if not isinstance(t,tuple): return t
    return f"{show(t[0])} ({show(t[1])})" if isinstance(t[1],tuple) else f"{show(t[0])} {show(t[1])}"
MAXP=int(sys.argv[1]); MAXQ=int(sys.argv[2]); found=0
for np in range(1,MAXP+1):
  for P in gen(np):
    for nq in range(1,MAXQ+1):
      for Q in gen(nq):
        c=headcert(build(P,[('S',P),'z',Q]))
        if not c: continue
        try:
            nf(build(P,[Q,build('S',[P,Q])]),[20000])
        except (B,RecursionError): continue
        found+=1
        if found<=15: print('P =',show(P),' Q =',show(Q),' cycle after',c,'steps  |P|+|Q| =',np+nq)
print('found',found)
