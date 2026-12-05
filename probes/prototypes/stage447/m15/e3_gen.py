# E3 inputs: INF-equal-style variants of candidate 1 (C0 = S S S B T, B = S (S (S Y)), T = S (S S)); Y = twin P1..P4.
P = {'P1': ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),
     'P2': ('S (S (S S) S) (S (S S) S)', 'S (S S (S (S S) S)) (S (S S (S S)) S)'),
     'P3': ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))'),
     'P4': ('S (S (S (S S)) S) (S (S S) S)', 'S (S (S S (S S)) S) (S (S (S S S)) S)')}
def Sk(k, x):
    for _ in range(k): x = '(S ' + x + ')'
    return x
def TT(m):
    x = '(S (S S))'
    for _ in range(m): x = '(S S ' + x + ')'
    return x
rows = []
for name, (y1, y2) in P.items():
    for which, Y in (('1', y1), ('2', y2)):
        pass
    def ctxs():
        for k in range(1, 7):
            yield f'B=S^{k}', lambda Y, k=k: f'S S S {Sk(k, "(" + Y + ")")} (S (S S))'
        for m in range(0, 4):
            yield f'T=tower{m}', lambda Y, m=m: f'S S S {Sk(3, "(" + Y + ")")} {TT(m)}'
        yield 'Y in T', lambda Y: f'S S S {Sk(3, "(" + Y + ")")} (S (S ({Y})))'
        yield 'YY', lambda Y: f'S S S {Sk(3, "(" + Y + ")")} (S (S S)) ({Y})'
        yield 'C0 S', lambda Y: f'S S S {Sk(3, "(" + Y + ")")} (S (S S)) S'
        yield 'SSY', lambda Y: f'S S S {Sk(3, "(S S (" + Y + "))")} (S (S S))'
        yield 'SYS', lambda Y: f'S S S {Sk(3, "(S (" + Y + ") S)")} (S (S S))'
        yield 'S(SS)Y', lambda Y: f'S S S {Sk(3, "(S (S S) (" + Y + "))")} (S (S S))'
        yield 'C0[C0]', lambda Y: f'S S S {Sk(3, "(S S S " + Sk(3, "(" + Y + ")") + " (S (S S)))")} (S (S S))'
        yield 'saw-in-B', lambda Y: f'S S S {Sk(3, "((S (S S) (S S)) (S S (S (S S) (S S))) (" + Y + "))")} (S (S S))'
    for lab, f in ctxs():
        rows.append(f'{f(y1)} | {f(y2)} | {name} {lab}')
print('\n'.join(rows))
