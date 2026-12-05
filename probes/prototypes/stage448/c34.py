# n16 (1): script checks of the ingredients of the C34 (RC) refutation via the class of F(0,0).
import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
from stage447_sep import S, app, tower, fjb, C_NUM, spine, size, step_at, show, ladder, check, Budget

def head_step(t):
    h, args = spine(t)
    assert len(args) >= 3
    return step_at(t, 'L' * (len(args) - 3))

def hsteps(t, k):
    for _ in range(k): t = head_step(t)
    return t

def Phi(b, X):  # S X (T_b c S X)
    return app(S, X, app(tower(b, C_NUM), S, X))

c = C_NUM
ok = True
# (U1) F(j,b) ->4 Phi_b(F(j-1,b)), (U2) F(0,b) ->5 Phi_{b+1}(F(b+1,b+1)), head steps, syntactic
for b in range(8):
    for j in range(1, 9):
        ok &= hsteps(fjb(j, b), 4) == Phi(b, fjb(j - 1, b))
    ok &= hsteps(fjb(0, b), 5) == Phi(b + 1, fjb(b + 1, b + 1))
print('U1/U2 unfolding identities (j<=8, b<8):', ok)
# (P) T_n c S X ->2 S X (T_{n-1} c S X)
ok2 = True
for n in range(1, 9):
    for (j, b) in [(0, 0), (1, 1), (3, 2), (0, 5)]:
        X = fjb(j, b)
        ok2 &= hsteps(app(tower(n, c), S, X), 2) == app(S, X, app(tower(n - 1, c), S, X))
print('P peel identity:', ok2)
# (W) c S X ->5 X W (S X W), W = S (S S S) X
ok3 = True
for (j, b) in [(0, 0), (1, 1), (3, 2), (0, 5)]:
    X = fjb(j, b); W = app(S, app(S, S, S), X)
    ok3 &= hsteps(app(c, S, X), 5) == app(X, W, app(S, X, W))
print('W identity c S X ->5 X W (S X W):', ok3)
# (N) head run of c S F(j,b): never < 3 spine args within the budget
for (j, b) in [(0, 0), (1, 1), (3, 2), (0, 5), (6, 6)]:
    t = app(c, S, fjb(j, b)); n = 0; minargs = 99
    while n < 3000 and size(t) < 200000:
        h, args = spine(t); minargs = min(minargs, len(args))
        if len(args) < 3: break
        t = head_step(t); n += 1
    print('N head run c S F(%d,%d): %d head steps, min spine args %d, final size %d' % (j, b, n, minargs, size(t)))

# The members of [F(0,0)]: head-normalise the LEFT component repeatedly; record the layer indices a_i.
def member(depth):
    """returns (layers, inner) with F(0,0) ->* S L1 Y1, L1 = S L2 Y2, ... ; Yi = T_{a_i} c S X_i"""
    layers = []; cur = fjb(0, 0)
    for _ in range(depth):
        k = 0; t = cur
        while True:
            h, args = spine(t)
            if len(args) < 3: break
            t = head_step(t); k += 1
        _, (L, Y) = spine(t)
        layers.append(Y); cur = L
    return layers, cur

def a_of(Y):
    # Y = T_a c S X: spine of Y is T_a c applied to S, X
    f = Y[0][0]; a = 0
    while f != C_NUM:
        assert f[0] == (S, S); f = f[1]; a += 1
    return a

layers, inner = member(14)
print('layer indices a_i along the left path of F(0,0):', [a_of(Y) for Y in layers])

def rebuild(layers, inner):
    t = inner
    for Y in reversed(layers): t = app(S, t, Y)
    return t

def bump(Y, p):
    T = Y[0][0]; X = Y[1]
    return app(tower(p, T), S, X) if False else app(tower(a_of(Y) + p, C_NUM), S, X)

if len(sys.argv) > 1 and sys.argv[1] == 'sep':
    import time
    bud = Budget()
    def run(name, x, y):
        t0 = time.time()
        v, k, cert = ladder(x, y, budget=bud)
        extra = ''
        if cert is not None:
            st = 1 + max(max(tr[0], tr[1], tr[2]) for tr in cert.trans)
            extra = 'check=%s states<=%d trans=%d' % (check(cert, x, y), st, len(cert.trans))
        print('%s: %s k=%s %s %.1fs size %d/%d' % (name, v, k, extra, time.time() - t0, size(x), size(y)), flush=True)
    for i in (0, 2, 5):
        Y = layers[i]
        for p in (1, 2):
            run('crux layer %d a=%d p=%d' % (i, a_of(Y), p), Y, bump(Y, p))
    for d in (3, 6):
        ls, inn = member(d)
        m = rebuild(ls, inn)
        for p in (1,):
            ls2 = ls[:-1] + [bump(ls[-1], p)]
            run('member depth %d (a=%d) vs bump p=%d' % (d, a_of(ls[-1]), p), m, rebuild(ls2, inn))
