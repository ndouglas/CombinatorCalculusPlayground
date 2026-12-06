from lazy413 import *
def fixed(t, u, budget):
    q = deque([(t, u)]); n = 0
    while q and n < budget:
        x, y = q.popleft(); n += 1
        if x == y: continue
        kx, cx = L.node(x); ky, cy = L.node(y)
        if kx[0] != ky[0] or (kx[0] != 'L' and kx != ky): return ('differs', n, kx[0], ky[0])
        q.extend(zip(cx, cy))   # L-nodes: compare the common prefix of permanent items only
    return ('agree', n)
if __name__ == "__main__":
   for l in open("pairs17.txt"):
      s1, s2 = l.strip().split(' | ')
      print(L.lazy_compare(p412(s1), p412(s2), 600)[:2], fixed(p412(s1), p412(s2), 600)); I.reset()
