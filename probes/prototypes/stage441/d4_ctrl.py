import sys, json
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_inv import *
def sep_pair(ystr, lsym, K, which):
    cx = Ctx(ystr, lsym, K)
    W1 = lambda: cx.stream('Z', cx.slots('W0'), K)
    W0 = lambda: cx.stream('W0', [], K)
    Wp = lambda: cx.stream('Wp', [], K)
    A, B = {'11': (W1, W1), '00': (W0, W0), 'pp': (Wp, Wp), 'ZZ': (lambda: cx.stream('Z', [], K),) * 2,
            '1p': (W1, Wp)}[which]
    a, b = A(), B()
    for i, (x, y) in enumerate(zip(a, b)):
        if not compat_set(x, y):
            return i
    return None
rows = [json.loads(l) for l in open(sys.argv[1])]
for r in rows:
    ry, lsym = C.sym_round(r['y'])
    print(r['y'], [(w, [sep_pair(r['y'], lsym, k, w) for k in range(3)]) for w in ('11', '00', 'pp', 'ZZ', '1p')])
