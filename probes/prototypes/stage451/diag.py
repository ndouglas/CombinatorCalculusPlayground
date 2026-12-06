import sys
from base import *
import twinlib as TL, join as J
TL.setup(); TW = lambda x: TL.tw(x, '', [], {})
def walk(t, u, path, d, out):
    t, u = TW(t), TW(u)
    if t == u or d == 0: return
    nt, nu = J.nf(t), J.nf(u)
    if nt is not None or nu is not None:
        out.append((path, 'nf' if nt is not None else '-', 'nf' if nu is not None else '-', nt == nu, t, u)); return
    ht, hu = J.hnf(t), J.hnf(u)
    if ht is None or hu is None:
        out.append((path, 'h' if ht is not None else 'NOH', 'h' if hu is not None else 'NOH', None, t, u)); return
    a, b = spine(ht), spine(hu)
    if len(a) != len(b): out.append((path, 'arity', len(a), len(b), t, u)); return
    for i, (x, y) in enumerate(zip(a, b)): walk(x, y, path + (i,), d - 1, out)
for s in sys.argv[1:]:
    s1, s2 = s.split(' | ')
    out = []; walk(parse(s1), parse(s2), (), 20, out)
    print('==', s1)
    for o in out: print('  ', o[:4], size(o[4]), size(o[5]), '\n     ', show(o[4])[:200], '\n     ', show(o[5])[:200])
