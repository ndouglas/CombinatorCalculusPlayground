# usage: h8_run.py N tsv lo hi out.jsonl   — one JSON line per term
import sys, time, json, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import h8_lib as G, stage416_hc as H
N = int(sys.argv[1]); tsv = sys.argv[2]; lo, hi = int(sys.argv[3]), int(sys.argv[4]); out = sys.argv[5]
WALK = 400; NODECAP = 200_000; DMAX = 8
allt = [t for n in range(1, N + 1) for t in H.terms(n)]
H.freeze()
idx = [int(l.split('\t')[0]) for l in open(tsv)][lo:hi]
f = open(out, 'a'); T0 = time.time()
for i in idx:
    t = allt[i]; G.reset(); t1 = time.time()
    rec = {'i': i, 't': H.show(t), 'leaves': H.LV[t]}
    try:
        states = G.head_seq(t, WALK)
        rec['walk'] = len(states) - 1; rec['maxleaves'] = max(H.LV[s] for s in states)
        U = G.subterms_of(states)
        stset = set(states)
        rec['literal_state_hits'] = len(U & stset)          # Theorem 14 sanity: must be 0
        rec['cand'] = len(U)
        U0 = [u for u in U if len(H.spine(u)) >= 3]          # spine < 3 = hnf (S, S a, S a b)
        rec['f0'] = len(U0)
        surv = {1: [], 2: [], 3: []}
        for u in U0:
            if G.live() > NODECAP: raise H.BudgetExceeded('live')
            if not G.agree(u, t, 1): continue
            surv[1].append(u)
            if not G.agree(u, t, 2): continue
            surv[2].append(u)
            if not G.agree(u, t, 3): continue
            surv[3].append(u)
        rec['d1'], rec['d2'], rec['d3'] = len(surv[1]), len(surv[2]), len(surv[3])
        lz = []; deep = []; joins = []
        for u in surv[3]:
            if G.live() > NODECAP: raise H.BudgetExceeded('live')
            r = G.lazy(u, t, 10_000)
            if r[0] != 'agree': continue
            lz.append(u)
            ad = G.agree_depth(u, t, DMAX)
            j = G.join(u, t)
            deep.append({'u': H.show(u)[:300], 'uleaves': H.LV[u], 'depth': ad, 'lazy_depth': r[2], 'join': j})
            if j: joins.append(H.show(u))
        rec['lazy'] = len(lz); rec['survivors'] = deep; rec['joins'] = len(joins)
        rec['status'] = 'ok'
    except H.BudgetExceeded as e:
        rec['status'] = 'skip:' + str(e)
    rec['live'] = G.live(); rec['sec'] = round(time.time() - t1, 2)
    f.write(json.dumps(rec) + '\n'); f.flush()
print(f"{len(idx)} terms in {time.time()-T0:.0f}s; maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20:.0f} MB")
