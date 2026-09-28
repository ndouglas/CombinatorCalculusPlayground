# Stage 405: THE EQUALITY TESTER, end to end. For 1 ≤ d ≤ D, 0 ≤ a ≤ A: the {S,C} term N_d N_a N_d P Q with
# P = S C C (C S C), Q = C (C C S) = C N_1. N = head-prefix repetition found (sound divergence certificate, any
# tail); H = normal form reached (leftmost-outermost, fuel 400000). Outcome: H exactly on a = d.
# Usage: python3 probes/stage405_equality_tester.py 30 60
import sys
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'stage405_pq_search.py')).read().split("MAXP=")[0])
P=(((('S','C'),'C'),(('C','S'),'C'))); Q=('C',('C','C'),)
Q=('C',(('C','C'),'S'))
def N(j):
    t='S'
    for _ in range(j): t=(('C','C'),t)
    return t
D=int(sys.argv[1]); A=int(sys.argv[2])
rows=[]; bad=[]
for d in range(1,D+1):
    row=''
    for a in range(0,A+1):
        t=build(N(d),[N(a),N(d),P,Q])
        c=headcert(t,maxn=20000,cap=100000)
        if c: row+='N'; 
        else:
            try: nf(t,[400000]); row+='H'
            except (B,RecursionError): row+='?'
        if a==d and row[-1]!='H': bad.append((a,d,row[-1]))
        if a>d and row[-1]!='N': bad.append((a,d,row[-1]))
    rows.append(row); print('%3d %s'%(d,row))
print('violations (diagonal not H, or a>d not N):',bad)
