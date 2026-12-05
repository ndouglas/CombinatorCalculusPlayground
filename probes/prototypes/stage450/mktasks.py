import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as SP
P='/Users/nathan/Projects/CombinatorCalculusPlayground/probes/prototypes/stage447/l14/'
Y1s='(S (S (S S) S) (S S S))'; Y2s='(S (S S (S S S)) (S (S S S) S))'
def rows(path):
    return [[x.strip() for x in l.split('|')] for l in open(path) if l.strip() and not l.startswith('#')]
ex = rows('ex32.txt')
# applied-hole twin contexts: trees over S,H with <= 6 leaves, >=1 H, every H a left child
def trees(n):
    if n == 1: return ['S', 'H']
    out = []
    for k in range(1, n):
        for f in trees(k):
            for a in trees(n - k):
                out.append((f, a))
    return out
def ok(t, applied=False):
    if t == 'H': return applied
    if t == 'S': return True
    return ok(t[0], True) and ok(t[1], False)
def has(t): return t == 'H' or (t != 'S' and (has(t[0]) or has(t[1])))
def sh(t, y):
    if t == 'S': return 'S'
    if t == 'H': return y
    return '(' + sh(t[0], y) + ' ' + sh(t[1], y) + ')'
app = []
for n in range(2, 7):
    for t in trees(n):
        if has(t) and ok(t): app.append((sh(t, Y1s), sh(t, Y2s), 'applied-ctx'))
import random
random.seed(17)
appS = random.sample(app, 150)
ctrl = rows(P + 'ctrl.txt') + rows(P + 'joinedctrl.txt') + [r for r in rows(P + 'twins.txt') if 'applied' in r[2] and 'unapplied' not in r[2]]
print(len(app), len(ctrl), file=sys.stderr)
with open(sys.argv[1], 'w') as f:
    for i, (a, b, lab) in enumerate(ex):
        for K in (3, 4, 5):
            for mode in ('ey', 'all'):
                f.write('ex%d\t%s\t%s\t%d\t%s\t1500\t150000\n' % (i, a, b, K, mode))
with open(sys.argv[2], 'w') as f:
    for i, (a, b, lab) in enumerate(appS):
        for K in (3, 4):
            f.write('app%d\t%s\t%s\t%d\tey\t300\t60000\n' % (i, a, b, K))
    for i, (a, b, lab) in enumerate(ctrl):
        f.write('ctrl%d\t%s\t%s\t3\tey\t120\t30000\n' % (i, a, b))
