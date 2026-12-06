from base import *
P = [l.strip().split(' | ') for l in open('pairs17.txt')]
terms = sorted({x for p in P for x in p})
for s in terms:
    t = parse(s); X = arg(arg(t))
    u = X; lens = []
    for k in range(400):
        lens.append(len(spine(u)))
        v = head_step(u)
        if v is None: print('HNF', k); break
        u = v
    print(s, '\n  X spine lens:', lens[:80], '... max', max(lens), 'final', lens[-1])
