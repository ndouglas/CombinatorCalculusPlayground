# Stage 402e (NEGATIVE): Endrullis–Zantema tree-automaton certificates for phase 2, searched by SAT.
# Needs python-sat (`pip install python-sat`); not part of the pure-python probe set.
# A certificate is an NFA (states Q, leaf states, transitions δ ⊆ Q³, accepting F) with
#   closure  for each rule l → r and each assignment of states to the variables, every state
#            reachable by l is reachable by r (so L(A) is closed under rewriting);
#   no NF    no normal form reaches F (over-approximated reachability of the NF classes);
#   target   the target term reaches F.
# Then every accepted term has a redex and all its reducts are accepted: no normal form.
#  SC level: signature {S, C, app}, rules S x y z → x z (y z), C x y z → x z y; target S N_a N_b S N_d.
#  NC level: leaves 0..m, rules (j+1) x y → x y j, 0 x y z → x z (y z); target the NC term 0 a b 0 d.
# Target: k = 10's phase-2 start (a, b, d) = (1, 1, 4) (the J-chain, the simplest attractor).
# Usage: <python with pysat> probes/stage402_ez_sat.py [nSC=7] [nNC=6]
import sys, itertools, time
from pysat.solvers import Cadical153
class V:
    def __init__(s): s.n=0; s.m={}
    def __call__(s,*k):
        if k not in s.m: s.n+=1; s.m[k]=s.n
        return s.m[k]
def sc_term_table(targets):
    # hash-consed SC terms; node: ('S'|'C') or (l,r)
    tab={}; nodes=[]
    def mk(x):
        if x not in tab: tab[x]=len(nodes); nodes.append(x)
        return tab[x]
    S=mk('S'); C=mk('C'); CC=mk((C,C))
    N=[S]
    def num(n):
        while len(N)<=n: N.append(mk((CC,N[-1])))
        return N[n]
    def app(*xs):
        t=xs[0]
        for x in xs[1:]: t=mk((t,x))
        return t
    roots=[app(S,num(a),num(b),S,num(d)) for (a,b,d) in targets]
    return nodes, roots
def solve(n, targets, extra_reject=()):
    v=V(); cl=[]
    Q=range(n)
    d=lambda p,q,r: v('d',p,q,r)
    for p,q in itertools.product(Q,Q):
        pass
    # closure S
    for p1,q1 in itertools.product(Q,Q):
        for s in Q: cl.append([-v('lS',s),-d(s,p1,q1),v('LS1',p1,q1)])
    for p1,q1,p2,q2 in itertools.product(Q,Q,Q,Q):
        cl.append([-v('LS1',p1,q1),-d(q1,p2,q2),v('LS2',p1,p2,q2)])
    for p1,p2,q2,p3,q in itertools.product(Q,Q,Q,Q,Q):
        cl.append([-v('LS2',p1,p2,q2),-d(q2,p3,q),v('WS',p1,p2,p3,q)])
    for p1,p2,p3,q in itertools.product(Q,Q,Q,Q):
        # WS -> exists u,v: d(p1,p3,u) & d(p2,p3,v) & d(u,v,q)
        ors=[-v('WS',p1,p2,p3,q)]
        for u,w in itertools.product(Q,Q):
            t=v('tS',p1,p2,p3,q,u,w); ors.append(t)
            cl += [[-t,d(p1,p3,u)],[-t,d(p2,p3,w)],[-t,d(u,w,q)]]
        cl.append(ors)
    # closure C: C x y z -> x z y
    for p1,q1 in itertools.product(Q,Q):
        for s in Q: cl.append([-v('lC',s),-d(s,p1,q1),v('LC1',p1,q1)])
    for p1,q1,p2,q2 in itertools.product(Q,Q,Q,Q):
        cl.append([-v('LC1',p1,q1),-d(q1,p2,q2),v('LC2',p1,p2,q2)])
    for p1,p2,q2,p3,q in itertools.product(Q,Q,Q,Q,Q):
        cl.append([-v('LC2',p1,p2,q2),-d(q2,p3,q),v('WC',p1,p2,p3,q)])
    for p1,p2,p3,q in itertools.product(Q,Q,Q,Q):
        ors=[-v('WC',p1,p2,p3,q)]
        for u in Q:
            t=v('tC',p1,p2,p3,q,u); ors.append(t)
            cl += [[-t,d(p1,p3,u)],[-t,d(u,p2,q)]]
        cl.append(ors)
    # NF over-approximation
    for q in Q:
        cl.append([-v('lS',q),v('R','S',q)]); cl.append([-v('lC',q),v('R','C',q)])
        for c in ['S','S1','S2','C','C1','C2']: cl.append([-v('R',c,q),v('R','any',q)])
        cl.append([-v('R','any',q),-v('F',q)])
    for p,q,r in itertools.product(Q,Q,Q):
        for c,c2 in [('S','S1'),('S1','S2'),('C','C1'),('C1','C2')]:
            cl.append([-v('R',c,p),-v('R','any',q),-d(p,q,r),v('R',c2,r)])
    # targets: run vars
    nodes, roots = sc_term_table(targets)
    for i,x in enumerate(nodes):
        cl.append([v('run',i,q) for q in Q])
        if x=='S':
            for q in Q: cl.append([-v('run',i,q),v('lS',q)])
        elif x=='C':
            for q in Q: cl.append([-v('run',i,q),v('lC',q)])
        else:
            l,r=x
            for q,a,b in itertools.product(Q,Q,Q):
                cl.append([-v('run',i,q),-v('run',l,a),-v('run',r,b),d(a,b,q)])
    for rt in roots:
        for q in Q: cl.append([-v('run',rt,q),v('F',q)])
    # at-most-one run state per node not needed (any run is fine) 
    s=Cadical153(bootstrap_with=cl)
    ok=s.solve()
    if not ok: return None
    m=set(x for x in s.get_model() if x>0)
    val=lambda *k: v.m.get(k) in m
    aut={'n':n,'lS':[q for q in Q if val('lS',q)],'lC':[q for q in Q if val('lC',q)],
         'F':[q for q in Q if val('F',q)],'d':sorted((p,q,r) for p,q,r in itertools.product(Q,Q,Q) if val('d',p,q,r))}
    return aut
# ---- NC level ----
def curry_nodes(roots, H, A):
    # convert hash-consed NC (head,args) DAG into binary app DAG nodes: ('L',j) or ('A',l,r)
    tab={}; nodes=[]
    def mk(x):
        if x not in tab: tab[x]=len(nodes); nodes.append(x)
        return tab[x]
    memo={}
    def conv(t):
        if t in memo: return memo[t]
        # iterative over args
        cur=mk(('L',H[t]))
        for x in A[t]:
            cur=mk(('A',cur,conv(x)))
        memo[t]=cur; return cur
    rs=[conv(r) for r in roots]
    return nodes, rs
def encode(n, m, nodes, rs):
    v=V(); cl=[]; Q=range(n)
    d=lambda p,q,r: v('d',p,q,r)
    lf=lambda j,q: v('lf',j,q)
    # rule j>=1: j x y -> x y (j-1)
    for j in range(1,m+1):
        for s,p1,q1 in itertools.product(Q,Q,Q):
            cl.append([-lf(j,s),-d(s,p1,q1),v('L1',j,p1,q1)])
        for p1,q1,p2,q in itertools.product(Q,Q,Q,Q):
            cl.append([-v('L1',j,p1,q1),-d(q1,p2,q),v('W',j,p1,p2,q)])
        for p1,p2,q in itertools.product(Q,Q,Q):
            ors=[-v('W',j,p1,p2,q)]
            for u,w in itertools.product(Q,Q):
                t=v('tn',j,p1,p2,q,u,w); ors.append(t)
                cl += [[-t,d(p1,p2,u)],[-t,lf(j-1,w)],[-t,d(u,w,q)]]
            cl.append(ors)
    # rule 0: 0 x y z -> x z (y z)
    for s,p1,q1 in itertools.product(Q,Q,Q):
        cl.append([-lf(0,s),-d(s,p1,q1),v('S1',p1,q1)])
    for p1,q1,p2,q2 in itertools.product(Q,Q,Q,Q):
        cl.append([-v('S1',p1,q1),-d(q1,p2,q2),v('S2',p1,p2,q2)])
    for p1,p2,q2,p3,q in itertools.product(Q,Q,Q,Q,Q):
        cl.append([-v('S2',p1,p2,q2),-d(q2,p3,q),v('WS',p1,p2,p3,q)])
    for p1,p2,p3,q in itertools.product(Q,Q,Q,Q):
        ors=[-v('WS',p1,p2,p3,q)]
        for u,w in itertools.product(Q,Q):
            t=v('tS',p1,p2,p3,q,u,w); ors.append(t)
            cl += [[-t,d(p1,p3,u)],[-t,d(p2,p3,w)],[-t,d(u,w,q)]]
        cl.append(ors)
    # NF over-approximation: classes (j,k): j>=1:k<2 ; j=0: k<3
    classes=[('z',0),('z',1),('z',2),('p',0),('p',1)]
    for q in Q:
        cl.append([-lf(0,q),v('R','z',0,q)])
        for j in range(1,m+1): cl.append([-lf(j,q),v('R','p',0,q)])
        for c in classes: cl.append([-v('R',c[0],c[1],q),v('Rany',q)])
        cl.append([-v('Rany',q),-v('F',q)])
    for p,q,r in itertools.product(Q,Q,Q):
        for c,c2 in [(('z',0),('z',1)),(('z',1),('z',2)),(('p',0),('p',1))]:
            cl.append([-v('R',c[0],c[1],p),-v('Rany',q),-d(p,q,r),v('R',c2[0],c2[1],r)])
    # runs
    for i,x in enumerate(nodes):
        cl.append([v('run',i,q) for q in Q])
        if x[0]=='L':
            for q in Q: cl.append([-v('run',i,q),lf(x[1],q)])
        else:
            _,l,r=x
            for q,a,b in itertools.product(Q,Q,Q):
                cl.append([-v('run',i,q),-v('run',l,a),-v('run',r,b),d(a,b,q)])
    for rt in rs:
        for q in Q: cl.append([-v('run',rt,q),v('F',q)])
    return v, cl
def solve_nc(n, m, nodes, rs, timeout=None):
    v,cl=encode(n,m,nodes,rs); Q=range(n)
    s=Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    M=set(x for x in s.get_model() if x>0)
    val=lambda *k: k in v.m and v.m[k] in M
    return {'n':n,'m':m,'lf':{j:[q for q in Q if val('lf',j,q)] for j in range(m+1)},
            'F':[q for q in Q if val('F',q)],
            'd':sorted((p,q,r) for p,q,r in itertools.product(Q,Q,Q) if val('d',p,q,r))}
if __name__ == "__main__":
    nSC = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    nNC = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    # positive control (NC level, leaf 0 = S): S S S (S S S) (S S S (S S S)) needs 5 states (as Endrullis–Zantema's S automaton)
    pc = [('L', 0), ('A', 0, 0), ('A', 1, 0), ('A', 2, 2), ('A', 3, 3)]   # S S | S S S | SSS(SSS) | root
    for n in range(2, 7):
        t0 = time.time(); r = solve_nc(n, 0, pc, [4])
        print(f"control S S S (S S S) (S S S (S S S)), NC level, {n} states: {'SAT' if r else 'UNSAT'}  ({time.time() - t0:.1f}s)", flush=True)
        if r: break
    for n in range(2, nSC + 1):
        t0 = time.time(); r = solve(n, [(1, 1, 4)])
        print(f"SC level, {n} states: {'SAT ' + str(r) if r else 'UNSAT'}  ({time.time() - t0:.1f}s)", flush=True)
    # NC target 0 1 1 0 4 as a curried DAG
    nodes = [('L', 0), ('L', 1), ('A', 0, 1), ('A', 2, 1), ('A', 3, 0), ('L', 4), ('A', 4, 5)]
    for n in range(2, nNC + 1):
        t0 = time.time(); r = solve_nc(n, 4, nodes, [6])
        print(f"NC level, {n} states: {'SAT ' + str(r) if r else 'UNSAT'}  ({time.time() - t0:.1f}s)", flush=True)
