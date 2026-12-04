import sys, time
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import h8_lib as G, stage416_hc as H
N = int(sys.argv[1]); out = sys.argv[2]
allt = [t for n in range(1, N + 1) for t in H.terms(n)]
H.freeze(); t0 = time.time(); keep = []
for i, t in enumerate(allt):
    G.reset()
    if H.LV[t] < N and len(sys.argv) > 3: continue
    u = t; ok = True
    for _ in range(600):
        u = H.head_step(u)
        if u is None: ok = False; break
    if ok: keep.append(i)
with open(out, 'w') as f:
    for i in keep: f.write(f"{i}\t{H.LV[allt[i]]}\t{H.show(allt[i])}\n")
print(f"<= {N}: {len(allt)} terms, no hnf within 600 head steps: {len(keep)} ({time.time()-t0:.0f}s)")
