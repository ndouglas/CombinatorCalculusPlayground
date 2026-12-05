# re-check every JSONL certificate with stage447_sep.check on the ORIGINAL pair (fresh process, from JSON)
import sys, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as SP
setf, certf = sys.argv[1], sys.argv[2]
rows = [l.rstrip('\n').split(' | ') for l in open(setf) if l.strip() and not l.startswith('#')]
n = ok = 0
for l in open(certf):
    r = json.loads(l)
    if 'cert' not in r: continue
    a, b, lab = rows[r['i']]
    assert lab == r['lab']
    c = r['cert']
    cert = SP.Cert(c['sv'], tuple(tuple(x) for x in c['trans']), tuple(tuple(x) for x in c['reach']), c['q1'], c['q2'])
    n += 1
    if SP.check(cert, SP.parse(a), SP.parse(b)): ok += 1
    else: print('REJECT', r['i'], lab)
print(certf, 'certs', n, 'accepted', ok)
