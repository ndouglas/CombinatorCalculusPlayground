import sys, json, collections
rows = {}
for fn in sys.argv[1:]:
    for l in open(fn):
        r = json.loads(l); rows[(r['pair'], r.get('n'), r['idx'])] = r
rows = list(rows.values())
fk = 'fam' if 'fam' in rows[0] else 'n'
print('rows', len(rows))
print('by family/class:'); c = collections.Counter((r['pair'], r.get(fk), r['cls']) for r in rows)
for k, v in sorted(c.items(), key=str): print('  ', k, v)
print('real path-follow verdicts on exposed:', collections.Counter(tuple(r['real']) if isinstance(r.get('real'), list) else r.get('real') for r in rows if r['cls'] == 'exposed'))
print('shapes:', collections.Counter((r['exp']['kind'], r['exp']['shape']) for r in rows if r['cls'] == 'exposed').most_common())
print('depths:', sorted(collections.Counter(r['exp']['depth'] for r in rows if r['cls'] == 'exposed').items()))
print('top-level path start:', collections.Counter(r['exp']['path'].split('.')[0][0] for r in rows if r['cls'] == 'exposed'))
print('shallowest flag:', collections.Counter(r['exp'].get('shallowest', True) for r in rows if r['cls'] == 'exposed'))
print('held>0:', sum(1 for r in rows if r.get('exp', {}).get('held', 0) > 0))
print('lazy verdicts (exposed):', collections.Counter((r['lazy'][0] if isinstance(r.get('lazy'), list) else r.get('lazy')) for r in rows if r['cls'] == 'exposed'))
for r in rows:
    if r['cls'] in ('NOT-EXPOSED', 'budget') or (r['cls'] == 'exposed' and r.get('real') != ['verified-differ']):
        print('  OPEN/odd', r['pair'], r.get(fk), r['idx'], r['ctx'][:70], r['cls'], r.get('exp'), r.get('real'), r.get('cert'), r.get('lazy'), r.get('lazy_deep'))
