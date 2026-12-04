# g7 part A verification: for every key group of size > 1 (H groups: lazy INF compare + conv on y v0);
# for every pair, mark DERIVED if X, Y differ only at positions holding a smaller verified twin pair.
import sys, json, collections, itertools, resource, time
import g7_hc as H
H.NF_SIZE = 20000; H.NF_STEPS = 3000; H.HCAP = 3000
rows = [json.loads(l) for l in open('g7_twins_all.jsonl')]
g = collections.defaultdict(list)
for r in rows:
    if r['k'] != 'B': g[r['key']].append(r)
groups = [v for v in g.values() if len(v) > 1]
H.freeze(); t0 = time.time()
out = []
for v in groups:
    for a, b in itertools.combinations(v, 2):
        H.reset()
        x = H.parse(a['y']); y = H.parse(b['y'])
        if a['k'] == 'N': verdict = ('nf-equal', 'proof')
        else:
            try:
                H.NF_SIZE = 400; H.NF_STEPS = 600
                r = H.lazy_compare(H.app(x, H.V0), H.app(y, H.V0), 10000)
                c = H.conv(H.app(x, H.V0), H.app(y, H.V0), 200, 10) if r[0] == 'agree' else None
                verdict = (r[0] + '@%d' % r[1], {True: 'conv-proof', False: 'conv-refuted', None: 'conv-?'}[c])
            except H.BudgetExceeded: verdict = ('budget', '-')
            H.NF_SIZE = 20000; H.NF_STEPS = 3000
        out.append((a['n'], a['y'], b['n'], b['y'], verdict))
# derived test
H.reset()
tw = [(H.parse(a), H.parse(c)) for (n1, a, n2, c, v) in out if v[0].startswith(('nf-equal', 'agree'))]
twset = set(tw) | set((b, a) for a, b in tw)
def diffsites(x, y, acc):
    if x == y: return True
    if (x, y) in twset: acc.append((x, y)); return True
    if x < H.NATOMS or y < H.NATOMS: return False
    return diffsites(H.L[x], H.L[y], acc) and diffsites(H.R[x], H.R[y], acc)
for (n1, a, n2, c, v) in out:
    x, y = H.parse(a), H.parse(c)
    acc = []
    der = False
    # derived iff the difference is made of strictly smaller twin pairs
    if H.L[x] is not None and H.L[y] is not None:
        acc2 = []
        if diffsites(H.L[x], H.L[y], acc2) and diffsites(H.R[x], H.R[y], acc2): der = [ (H.show(p), H.show(q)) for p, q in acc2]
    print(n1, '|', a, '||', n2, '|', c, '|', v, '| DERIVED from' if der else '| PRIMITIVE', der if der else '')
print('pairs', len(out), collections.Counter(v[0].split('@')[0] + '/' + v[1] for *_, v in out), '%.0fs' % (time.time() - t0),
      'maxrss %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
