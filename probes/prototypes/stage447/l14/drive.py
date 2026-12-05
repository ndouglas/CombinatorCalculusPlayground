# L14 driver: for each line "t1 | t2 | label" run the separator ladder and a bounded join search; JSONL out.
import sys, json, time
from sep import *
import sep
from gsep import gladder
JOIN = True
def joinsearch(t1, t2, maxsize=60, maxn=400):
    """bounded BFS on both sides (reducts of size <= maxsize, <= maxn terms each); True if a common reduct is found"""
    if t1 == t2: return True
    seen = [{t1}, {t2}]; fr = [[t1], [t2]]
    while fr[0] or fr[1]:
        for s in (0, 1):
            nf = []
            for u in fr[s]:
                for v in reducts(u):
                    if v in seen[s] or size(v) > maxsize: continue
                    if v in seen[1 - s]: return True
                    seen[s].add(v); nf.append(v)
                    if len(seen[s]) > maxn: return None
            fr[s] = nf
    return None
inp, outp = sys.argv[1], sys.argv[2]
lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0; hi = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
tmax = float(sys.argv[5]) if len(sys.argv) > 5 else 30
JOIN = not (len(sys.argv) > 6 and sys.argv[6] == 'nojoin')
lines = [l for l in open(inp) if l.strip() and not l.startswith('#')][lo:hi]
with open(outp, 'a') as f:
    for k, l in enumerate(lines):
        a, b, lab = [x.strip() for x in l.split('|')]
        sep._tab.clear()
        t1, t2 = parse(a), parse(b); t0 = time.time()
        v, lev, log = gladder(t1, t2, hs=(0, 1, 2, 3, 4), tmax=tmax)
        if v == 'FAIL':
            v, lev, log2 = ladder(t1, t2, maxst=3000, tmax=tmax); log = log + log2
        dt = time.time() - t0
        j = joinsearch(t1, t2) if JOIN else 'skipped'
        st = [x for x in log if x[0] == lev][0][2:4] if lev else None
        rec = {'i': lo + k, 't1': a, 't2': b, 'label': lab, 'verdict': v, 'level': lev, 'size': st, 'join': j,
               'sec': round(dt, 2), 'log': [list(map(str, x)) for x in log]}
        f.write(json.dumps(rec) + '\n'); f.flush()
