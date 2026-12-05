# contexts over {S, hole} with <= L leaves, all holes filled with the same twin; P1..P4
import sys
P = {'P1': ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),
     'P2': ('S (S (S S) S) (S (S S) S)', 'S (S S (S (S S) S)) (S (S S (S S)) S)'),
     'P3': ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))'),
     'P4': ('S (S (S (S S)) S) (S (S S) S)', 'S (S (S S (S S)) S) (S (S (S S S)) S)')}
def ctxs(n):
    if n == 1: return ['S', 'H']
    out = []
    for k in range(1, n):
        for a in ctxs(k):
            for b in ctxs(n - k): out.append((a, b))
    return out
def show(c, y):
    if c == 'S': return 'S'
    if c == 'H': return '(' + y + ')'
    return '(' + show(c[0], y) + ' ' + show(c[1], y) + ')'
def holes_applied(c, fpos=False):
    if c == 'H': return fpos
    if c == 'S': return True
    return holes_applied(c[0], True) and holes_applied(c[1], False)
def has_hole(c):
    return c == 'H' or (isinstance(c, tuple) and (has_hole(c[0]) or has_hole(c[1])))
L = {'P1': int(sys.argv[1]), 'P2': int(sys.argv[2]), 'P3': int(sys.argv[2]), 'P4': int(sys.argv[2])}
for name, (y1, y2) in P.items():
    for n in range(1, L[name] + 1):
        for c in ctxs(n):
            if not has_hole(c): continue
            print(show(c, y1), '|', show(c, y2), '|', name + (':applied' if holes_applied(c) else ':unapplied'))
