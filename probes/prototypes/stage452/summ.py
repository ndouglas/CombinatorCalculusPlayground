import json, sys, collections
def fam(lab): return lab.split(':')[0]
for fn in sys.argv[1:]:
    R = [json.loads(l) for l in open(fn)]
    by = collections.defaultdict(list)
    for r in R: by[fam(r['label'])].append(r)
    print('==', fn, len(R), 'rows; checked', sum(r.get('checked', False) for r in R), '; both noHnf300', sum(all(r['nohnf300']) for r in R))
    for f, rs in sorted(by.items()):
        v = collections.Counter('%s r%s %s' % (r['verdict'].split('(')[0], r.get('round'), r.get('leaf_level') or '') for r in rs)
        sz = [max(r['size']) for r in rs]
        print('  %-18s %4d  size %d-%d  %s  maxsec %.1f' % (f, len(rs), min(sz), max(sz), dict(sorted(v.items())), max(r['sec'] for r in rs)))
