import sys
exec(open('probes/stage388_destructive_read.py').read().split("N=int(sys.argv[1])")[0])
N=int(sys.argv[1]); hits=[]; total=0
for n in range(1,N+1):
    for Z in gen(n):
        if count(Z,'p')!=1: continue
        total+=1
        t=build(Z,['x','y'])
        for _ in range(80):
            if size(t)>200: break
            h,args=spine(t)
            if h=='x':
                if len(args)==2 and args[0]==app(app('C','p'),'y') and args[1]=='y': hits.append((n,render(Z)))
                break
            u=lm(t)
            if u is None: break
            t=u
print(f"rest-last own-rest cells Z ≤ {N}: {total} candidates; Z x y ->* x (C p y) y: {len(hits)}")
for h in hits[:10]: print("  ",h)
