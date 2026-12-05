# Stage 443 family: saw2F(j, b, y) = T_j c (T_{b+1} c) y, c = S (S S) (S S), T_n x = (S S)^n x; twins P1..P4
import sys
P = {'P1': ('S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'),
     'P2': ('S (S (S S) S) (S (S S) S)', 'S (S S (S (S S) S)) (S (S S (S S)) S)'),
     'P3': ('S (S (S S) (S S)) (S S (S S))', 'S (S (S S) (S S (S S))) (S (S S S) (S S))'),
     'P4': ('S (S (S (S S)) S) (S (S S) S)', 'S (S (S S (S S)) S) (S (S (S S S)) S)')}
C = '(S (S S) (S S))'
def tower(n, x):
    for _ in range(n): x = '(S S ' + x + ')'
    return x
def F(j, b, y): return '(' + tower(j, C) + ' ' + tower(b + 1, C) + ' (' + y + '))'
J, B = int(sys.argv[1]), int(sys.argv[2])
for name, (y1, y2) in P.items():
    for j in range(J + 1):
        for b in range(B + 1):
            print(F(j, b, y1), '|', F(j, b, y2), '|', f'saw {name} j={j} b={b}')
