# plant twin_1 at LR of #6321: head behaviour + canonical path
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
TW1 = 'S (S (S S) S) (S S S)'; TW2 = 'S (S S (S S S)) (S (S S S) S)'
for tw in (TW1, TW2):
    t = 'S (S S S) (S S) (%s) S' % tw
    st = Store(); u = st.parse(t)
    r = run(st, u, S)
    print(tw, 'head stop', r['stop'], r['steps'], 'head', D.NAMES[r['h']] if r['h'] < 4 else r['h'], 'args', len(r['stk']))
    if r['stop'] != 'cap':
        print('   hnf', [st.show(a, 120) for a in reversed(r['stk'])])
    st, o = trace_nodes(t, 'LR', 30)
    print('  canonical', o['outcome'], o['why'], o['levels'], o.get('shape'), o.get('peel'))
