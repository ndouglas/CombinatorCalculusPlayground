# usage: h8_run2.py N tsv lo hi out.jsonl   — one JSON line per term
import sys, time, json, resource, signal
class TimeUp(Exception): pass
def _alarm(*a): raise TimeUp()
signal.signal(signal.SIGALRM, _alarm)
import os
TLIM = int(os.environ.get('H8_TLIM', 60))
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import h8_lib2 as G, stage416_hc as H
N = int(sys.argv[1]); tsv = sys.argv[2]; lo, hi = int(sys.argv[3]), int(sys.argv[4]); out = sys.argv[5]
WALK = 400; DMAX = 10; WALKCAP = 120_000
allt = [t for n in range(1, N + 1) for t in H.terms(n)]
H.freeze()
idx = [int(l.split('\t')[0]) for l in open(tsv)][lo:hi]
f = open(out, 'a'); T0 = time.time()
def warm(x, d):
    if d == 0: return
    k = G.kind(x)
    for c in k[1]: warm(c, d - 1)
for i in idx:
    t = allt[i]; G.reset_term(); t1 = time.time(); stage = ['start']
    signal.alarm(TLIM)
    rec = {'i': i, 't': H.show(t), 'leaves': H.LV[t]}
    try:
        warm(t, 3)
        states = G.head_seq(t, WALK, WALKCAP)
        rec['walk'] = len(states) - 1; rec['maxleaves'] = max(H.LV[s] for s in states)
        rec['titems'] = len(G.kind(t)[1])
        G.mark_level1()
        U = G.subterms_of(states)
        rec['literal_state_hits'] = len(U & set(states))      # Theorem 14 sanity: must be 0
        rec['cand'] = len(U)
        stage[0] = 'screen'
        U0 = sorted(u for u in U if len(H.spine(u)) >= 3)      # spine < 3 = hnf (S, S a, S a b)
        rec['f0'] = len(U0)
        c = {1: 0, 2: 0, 3: 0}; s3 = []; capped = 0; short = 0; ex2 = []
        for u in U0:
            try:
                if G.agree(u, t, 1):
                    c[1] += 1
                    if G.kind(u)[2] < G.HC: short += 1
                    if G.agree(u, t, 2):
                        c[2] += 1
                        if len(ex2) < 2: ex2.append((H.LV[u], H.show(u)[:200]))
                        if G.agree(u, t, 3):
                            c[3] += 1; s3.append(u)
            except G.Cap:
                capped += 1; s3.append(u)        # unscreened: kept as a survivor
            G.rollback()
        rec['ex2'] = ex2; rec['d1'], rec['d2'], rec['d3'], rec['capped'], rec['short_horizon'] = c[1], c[2], c[3], capped, short
        stage[0] = 'post-d3'
        surv = []; nl = 0; cd = {4: 0, 5: 0, 6: 0}
        for u in s3:
            try:
                ok = True
                for d in (4, 5, 6):
                    if not G.agree(u, t, d): ok = False; break
                    cd[d] += 1
                if not ok:
                    G.rollback(); continue
                r = G.lazy(u, t, 10_000)
                if r[0] != 'agree':
                    G.rollback(); continue
                nl += 1
                ad = G.agree_depth(u, t, DMAX)
                G.rollback()
                j = G.join(u, t)
                surv.append({'u': H.show(u)[:300], 'uleaves': H.LV[u], 'depth': ad, 'lazy': r[1:], 'join': j})
            except G.Cap:
                surv.append({'u': H.show(u)[:300], 'uleaves': H.LV[u], 'depth': None, 'lazy': 'cap', 'join': None})
            G.rollback()
        rec['d4'], rec['d5'], rec['d6'] = cd[4], cd[5], cd[6]
        stage[0] = 'sanity'
        sf = 0                                   # soundness sanity: every head reduct t_k ~ t must pass depth 3
        for s_ in states[1::25]:
            try:
                if not G.agree(s_, t, 6): sf += 1
            except G.Cap: pass
            G.rollback()
        rec['sanity_fail'] = sf
        rec['lazy'] = nl; rec['survivors'] = surv; rec['joins'] = sum(1 for s in surv if s['join'])
        rec['status'] = 'ok'
    except G.Cap:
        rec['status'] = 'skip:cap'
    except TimeUp:
        rec['status'] = 'skip:time@' + stage[0]
        for k in ('cand', 'f0', 'walk'): rec.setdefault(k, 0)
    signal.alarm(0)
    rec['live'] = G.live(); rec['sec'] = round(time.time() - t1, 2)
    f.write(json.dumps(rec) + '\n'); f.flush()
print(f"{len(idx)} terms in {time.time()-T0:.0f}s; maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20:.0f} MB")
