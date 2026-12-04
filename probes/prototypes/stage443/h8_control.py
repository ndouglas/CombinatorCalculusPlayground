# positive controls: planted convertible "candidates" (a later head reduct t_60, and a random internal reduct of it)
# must pass every filter (d1..d6, lazy 10^4) and the join stage should certify them.
import sys, random, time
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import h8_lib2 as G, stage416_hc as H
rng = random.Random(7)
def rand_reduct(u, k):
    for _ in range(k):
        path = []; x = u
        for _ in range(200):
            if H.head_step(x) is not None and rng.random() < 0.25: break
            if x == H.S: break
            c = rng.random() < 0.5
            path.append((x, c)); x = H.R[x] if c else H.L[x]
        y = H.head_step(x)
        if y is None: continue
        for p, c in reversed(path):
            y = H.app(H.L[p], y) if c else H.app(y, H.R[p])
        u = y
    return u
N = 11
allt = [t for n in range(1, N + 1) for t in H.terms(n)]; H.freeze()
idx = [int(l.split('\t')[0]) for l in open(sys.argv[1])][::137]
res = {'pass_all': 0, 'n': 0, 'join_head': 0, 'pass_int': 0, 'n_int': 0, 'join_int': 0}
for i in idx:
    t = allt[i]; G.reset_term()
    st = G.head_seq(t, 60); u = st[-1]
    v = rand_reduct(u, 3)
    G.mark_level1()
    for tag, x in (('', u), ('_int', v)):
        if x == u and tag: continue
        res['n' + tag] += 1
        ok = all(G.agree(x, t, d) for d in range(1, 7)) and G.lazy(x, t, 10_000)[0] == 'agree'
        G.rollback(force=True)
        if ok: res['pass' + ('_all' if not tag else tag)] += 1
        if G.join(x, t): res['join' + ('_head' if not tag else tag)] += 1
        G.rollback(force=True)
print(len(idx), 'terms', res)
