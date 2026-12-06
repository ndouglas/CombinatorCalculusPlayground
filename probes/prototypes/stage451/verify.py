import sys, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
sys.setrecursionlimit(100000)
import stage447_sep as P
rows = [l for l in open('/Users/nathan/Projects/CombinatorCalculusPlayground/probes/prototypes/stage450/undecided_open.txt') if not l.startswith('#')]
ws = {w['row']: w for f in ('witness_resid.json', 'witness_twin.json') for w in json.load(open(f)) if w['ok']}
ok = 0; groups = {}
for i, l in enumerate(rows, 1):
    a, b, lab = l.rstrip('\n').split(' | ')[:3]
    w = ws[i]; assert (w['t'], w['u']) == (a, b)
    t, u = P.parse(a), P.parse(b)
    assert t != u
    rt, ru = P.replay(t, w['steps_t']), P.replay(u, w['steps_u'])
    assert rt == ru
    ok += 1; g = ' '.join(lab.split()[:3]) if lab.startswith('ctx7') else ' '.join(lab.split()[:2])
    g = g.split('@')[0] if 'refuted12' in g else g
    groups[g] = groups.get(g, 0) + 1
print('rows', len(rows), 'verified convertible', ok, groups)
print('max steps', max(len(w['steps_t']) + len(w['steps_u']) for w in ws.values()))
