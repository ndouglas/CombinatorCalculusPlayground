import json, collections, glob
def cls3(r):
    s = r['exp']['shape']
    if r['exp']['kind'] == 'bare': return 'E0 bare (twin itself is a permanent item / hnf argument)'
    if s.startswith('S □'): return 'E1 S-nf with twin as 1st argument (S y, S y a)'
    return 'E2 S-nf with twin as 2nd argument (S a y: S S y, S (S S) y, ...)'
for grp, files in [('engines', sorted(glob.glob('g7_eng2_P?.jsonl'))), ('contexts', sorted(glob.glob('g7_ctx_P?.jsonl')))]:
    rows = {}
    for fn in files:
        for l in open(fn):
            r = json.loads(l); rows[(r['pair'], r.get('n'), r['idx'])] = r
    rows = list(rows.values())
    print('==', grp, len(rows))
    print('  outcomes', collections.Counter(r['cls'] for r in rows))
    ex = [r for r in rows if r['cls'] == 'exposed']
    print('  exposure mechanism', collections.Counter(cls3(r) for r in ex))
    print('  depth by mechanism', {k: sorted(collections.Counter(r['exp']['depth'] for r in ex if cls3(r) == k).items()) for k in set(cls3(r) for r in ex)})
    print('  real verify', collections.Counter(str(r.get('real')) for r in ex))
    if grp == 'engines':
        print('  per pair/fam', sorted(collections.Counter((r['pair'], r['fam'], r['cls']) for r in rows).items()))
        print('  sawtooth families mech', collections.Counter((r['fam'], cls3(r)[:2]) for r in ex if r['fam'] != 'eight'))
