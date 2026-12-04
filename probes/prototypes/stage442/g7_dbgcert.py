import g7_hc as H, g7_lib as G
from g7_hc import Y, parse
G.install('P1'); H.freeze()
for s in ['S Y S S', 'S (S Y S S)', 'S Y S S (S (S Y S S)) (S (S Y S S) (S (S Y S S)))', 'S Y S (S Y S S)']:
    H.reset(); t = parse(s)
    us = H.head_items(t, 12)
    print(s, '| cert', G.cert(t), '| ua along head seq', [G.ua(u) for u in us][:12], '| hnf', H.hnf(t) is not None)
H.reset()
for c in ["S Y S (S Y S S)", "S Y Y (S Y Y S)", "S (S Y) (S Y S) S", "S Y S (S Y Y S)", "S Y Y (S Y S S)", "S (S Y) (S Y Y) S"]:
    H.reset(); print(c, G.timed(120, G.cert, parse(c), 10))
