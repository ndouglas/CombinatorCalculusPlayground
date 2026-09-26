# Stage 402: the a·b = 0 endings HALT. For every k ≤ 6000 whose phase-1 orbit (Stage 400 map F) ends at
# (a, b, 0, d) with a·b = 0, normalize the NC state 0 a b 0 d (the whole term: sc_dance_run reaches it with
# an empty tail). Outcome: 362 of 362 normalize, in at most 4 NC steps. Usage: python3 probes/stage402_ab0_halts.py
import sys
sys.argv=['x','3','3']
src=open('probes/stage400_sigma1_decoded.py').read().split('K_nc = int')[0]
exec(src)
K=int(6000); bad=[]; n=0; maxsteps=0
for k in range(3,K+1):
    a,b,c,d=end(k)
    if a==0 or b==0:
        n+=1; fuel=[10**6]
        try: nc_nf((0,(atom(a),atom(b),atom(0),atom(d))),fuel,10**6); maxsteps=max(maxsteps,10**6-fuel[0])
        except Exception as e: bad.append((k,a,b,d,str(e)))
print('a·b=0 endings k<=6000:',n,' normalize from the ending state:',n-len(bad),' failures:',bad[:10],' max NC steps',maxsteps)
