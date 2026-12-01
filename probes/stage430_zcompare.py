# Stage 430: compare the varying sub-terms of consecutive countdown items directly. Item 600+j of the 11-leaf sawtooth is
# S (S S) X Z_k S with Z_k = S (S S) (T_k u) a, k = 33 - j, X = T_34 c0, a = T_35 v. Lazy-compare Z_k vs Z_{k-1},
# T_k u a vs T_{k-1} u a, and the chain bottoms T_1 u a vs u a, T_1 v w vs v w, under BFS and DFS, both windows.
import sys
import stage416_hc as H
from stage417_decreasing import parse
from stage430_towers import layers3, describe, first_difference, first_difference_dfs
K = int(sys.argv[1]); BUD = int(sys.argv[2])
t = parse("S S S (S (S S)) (S (S S)) S"); items = H.permanent_items(t, K)
def parts(i):
    X, Z = H.spine(items[i])[1], H.spine(items[i])[2]
    SS, P, a = H.spine(Z)
    k, u = layers3(P)
    return X, Z, P, a, k, u
def cmp(name, x, y):
    for W, HZ in ((12, 120), (40, 400)):
        H.LZ_ITEMS, H.LZ_HORIZON = W, HZ
        b = first_difference(x, y, BUD); d = first_difference_dfs(x, y, BUD)
        print(f"  {name} window {W}: BFS {b[:4]} {b[4] or ''} | {b[5] or ''}", flush=True)
        print(f"  {name} window {W}: DFS {d[:3]} path {''.join(map(str, d[3] or ()))[:60]} {d[4] or ''} | {d[5] or ''}", flush=True)
for i in (601, 620, 630):
    X, Z, P, a, k, u = parts(i); X2, Z2, P2, a2, k2, u2 = parts(i + 1)
    assert X == X2 and a == a2 and u == u2 and k2 == k - 1, (k, k2)
    print(f"items {i}, {i+1}: k = {k}, {k2}; u = {H.show(u)}; a = {describe(a, layers3)}; core of X: {H.show(layers3(X)[1])}")
    cmp(f"Z_{k} vs Z_{k-1}", Z, Z2)
    cmp(f"T_{k} u a vs T_{k-1} u a", H.app(P, a), H.app(P2, a))
    if i == 601:
        T1ua = H.app(H.app(H.app(H.S, H.app(H.S, H.S)), u), a); ua = H.app(u, a)
        cmp("T_1 u a vs u a", T1ua, ua)
        n, v = layers3(a); w = H.app(H.spine(u)[1], a)   # the chain bottom one level down: T_n v w vs T_{n-1} v w with w = y a
        print(f"  a = T_{n} v, v = {H.show(v)}")
        Tn = a; Tn1 = H.R[a]
        cmp(f"T_{n} v (y a) vs T_{n-1} v (y a)", H.app(Tn, w), H.app(Tn1, w))
