# C: derivations of the typeSep separation for the 15 open y
import sys, json
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_inv import *
def R(t, lim=3):
    """compact rendering of a single type"""
    if t == '?' or t == 'D': return t
    if t[0] == 'h':
        return f'h{t[1]}' if len(t) == 2 else f'h{t[1]}(' + ','.join(R(a) for a in t[2]) + ')'
    return 'D[' + ' '.join(RS(p) for p in t[1][:lim]) + (' …' if len(t[1]) > lim else '') + ']'
def RS(S):
    xs = sorted(R(x, 2) for x in S)
    return xs[0] if len(xs) == 1 else '{' + '/'.join(xs) + '}'
def why(a, b):
    """a reason a and b are incompatible (assumes not compat(a, b))"""
    if a == 'D' or b == 'D' or a[0] != b[0]:
        return f'{R(a,0)} vs {R(b,0)}'
    if a[0] == 'h':
        if a[1] != b[1]: return f'arity h{a[1]} vs h{b[1]}'
        for i, (x, z) in enumerate(zip(a[2], b[2])):
            if not compat(x, z): return f'h{a[1]}.arg{i}: ' + why(x, z)
    for i, (A, B) in enumerate(zip(a[1], b[1])):
        if not compat_set(A, B): return f'D.pos{i}: ' + whyset(A, B)
    return 'UNEXPLAINED'
def whyset(A, B):
    rs = sorted(set(why(a, b) for a in A for b in B))
    return rs[0] if len(rs) == 1 else '[' + ' ; '.join(rs[:4]) + (' …' if len(rs) > 4 else '') + ']'
def has_q(x):
    if x == '?': return True
    if isinstance(x, frozenset): return any(has_q(e) for e in x)
    if isinstance(x, tuple): return any(has_q(e) for e in x[1:] if not isinstance(e, int))
    return False
for r in [json.loads(l) for l in open('e5_ys.jsonl')]:
    if r['c437'] != 'open': continue
    ry, lsym = C.sym_round(r['y'])
    for k in range(5):
        cx = Ctx(r['y'], lsym, k)
        L, Rt = cx.stream('W0', [], k), cx.stream('Z', cx.slots('W0'), k)
        p = next((i for i, (A, B) in enumerate(zip(L, Rt)) if not compat_set(A, B)), None)
        if p is not None: break
    A, B = L[p], Rt[p]
    print(json.dumps({'i': r['i'], 'y': r['y'], 'q': r['q'], 'depth': k, 'pos': p,
                      'left_item': show(([cx.yza, cx.a] + list(reversed(cx.slots('Wp'))) * 9)[p])[:90],
                      'right_item': show((list(reversed(cx.slots('W0'))) + list(reversed(cx.slots('Wp'))) * 9)[p])[:90],
                      'left_type': RS(A)[:400], 'right_type': RS(B)[:400], 'why': whyset(A, B)[:500],
                      '?_in_left': has_q(A), '?_in_right': has_q(B), 'nalts': [len(A), len(B)]}, ensure_ascii=False))
print('peakMB', round(peak_mb()))
