# fresh-process re-check of every certificate in a pdrv JSONL against its ORIGINAL set row (stage447_sep.check)
import sys, json, collections, os
sys.path.insert(0, os.environ.get('CCP_PROBES', '/Users/nathan/Projects/CombinatorCalculusPlayground/probes'))
import stage447_sep as SP
cache = {}
def rows(f):
    if f not in cache:
        cache[f] = [[x.strip() for x in l.rstrip('\n').split('|')] for l in open(f) if l.strip() and not l.startswith('#')]
    return cache[f]
acc = collections.Counter(); rej = collections.Counter()
for l in open(sys.argv[1]):
    r = json.loads(l)
    if 'cert' not in r: continue
    a, b, lab = rows(r.get('set', sys.argv[2] if len(sys.argv) > 2 else None))[r['i']]
    assert lab == r['lab'], (lab, r['lab'])
    c = r['cert']
    cert = SP.Cert(c['sv'], tuple(tuple(x) for x in c['trans']), tuple(tuple(x) for x in c['reach']), c['q1'], c['q2'])
    k = r.get('set', '-')
    if SP.check(cert, SP.parse(a), SP.parse(b)): acc[k] += 1
    else: rej[k] += 1; print('REJECT', k, r['i'])
print('accepted', dict(acc)); print('rejected', dict(rej))
