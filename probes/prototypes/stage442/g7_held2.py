import sys, time
import g7_hc as H, g7_lib as G
from g7_hc import Y, parse
y1s, y2s = G.install('P1'); H.freeze()
for c in sys.argv[1:]:
    H.reset(); sym = parse(c); print('===', c)
    def walk(x, d, pre):
        k = G.sym_children(x)
        if k[0] == 'N': print(pre, 'N', H.show(k[1], 120), 'ua=', G.ua(k[1])); return
        print(pre, k[0], len(k[1]), 'children; ua:', [i for i, a in enumerate(k[1]) if G.ua(a)])
        if d == 0: return
        for i, a in enumerate(k[1]):
            if G.ua(a): print(pre, ' child', i, H.show(a, 150)); walk(a, d - 1, pre + '    ')
    walk(sym, 3, '')
    us = H.head_items(sym, 300); sp = H.spine(us[-1])
    print(' bottom args at t=300:', [H.show(a, 80) for a in sp[-4:]])
    print(' cert:', G.timed(60, G.cert, sym))
