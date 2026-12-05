# k11_walk: random peel walks (uniform among the carrying hnf arguments / the first IMAX carrying permanent items)
# to depth DEPTH; exposure = node Y, Ybare run, or an hnf with Y as a direct argument.  Leaves: latent (0 live
# copies), no carrying copy, absorbed run, no item.  One Store per batch of 10 walks (reset).
# usage: k11_walk.py TERM PATH WALKS DEPTH SEED [PLANT]
import sys, json, random, time, resource
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
IMAX = 8

def walks(t, pos, nw, depth, seed, plant=None, batch=10):
    rng = random.Random(seed)
    ends = Counter(); exps = []; dep = Counter(); done = 0
    while done < nw:
        st = Store(1_500_000); memo = {}
        with D._deep():
            term = st.parse(t)
            if plant: term = replace_at(st, term, pos, st.parse(plant))
            sub = at(st, term, pos); root = replace_at(st, term, pos, Y)
            for _ in range(min(batch, nw - done)):
                done += 1; u = root; path = []
                try:
                    for d in range(depth + 1):
                        if u == Y: ends['exp_E0'] += 1; exps.append((d, ''.join(path), 'E0')); break
                        if not st.UA[u]: ends['nocarry'] += 1; break
                        if counts(st, u)[1] == 0: ends['latent'] += 1; break
                        if d == depth: ends['depth'] += 1; break
                        if u not in memo:
                            res = run(st, u, sub)
                            if res['stop'] == 'Ybare': memo[u] = ('exp', 'E0run')
                            elif res['stop'] == 'cap':
                                memo[u] = ('abs',) if absorbed(res) else ('kids', [(c, 'I%d' % j) for j, c in enumerate(KT.items(res, IMAX))])
                            elif res['stop'] == 'hnf':
                                args = list(reversed(res['stk']))
                                hit = [j for j, a in enumerate(args) if a == Y]
                                memo[u] = ('exp', 'E%d' % (hit[0] + 1)) if hit else ('kids', [(a, 'H%d' % j) for j, a in enumerate(args) if st.UA[a]])
                            else: memo[u] = ('other', res['stop'])
                        m = memo[u]
                        if m[0] == 'exp': ends['exp_' + m[1]] += 1; exps.append((d, ''.join(path), m[1])); break
                        if m[0] != 'kids': ends[m[0]] += 1; break
                        if not m[1]: ends['noitem'] += 1; break
                        u, lab = rng.choice(m[1]); path.append(lab)
                    dep[d] += 1
                except Budget:
                    ends['store'] += 1; break
        del st, memo
    return ends, exps, dep

if __name__ == '__main__':
    t, pos, nw, depth, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    plant = sys.argv[6] if len(sys.argv) > 6 else None
    t0 = time.time()
    ends, exps, dep = walks(t, pos, nw, depth, seed, plant)
    print('walks', nw, 'ends', dict(ends))
    print('end depth histogram', dict(sorted(dep.items())))
    print('exposures (first 10):', exps[:10])
    print('time %.1f peak RSS %.0f MB' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
