import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
sys.setrecursionlimit(100000)
from collections import deque
import stage413_lazy as L, stage413_inf as I
from stage412_conv_probe import show
def p412(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def seq():
        t = None
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            tk = toks[pos[0]]; pos[0] += 1
            if tk == '(':
                x = seq(); pos[0] += 1
            else: x = 0
            t = x if t is None else (t, x)
        return t
    return seq()
def lazy_trace(t, u, budget):
    q = deque([(t, u, ())]); n = 0
    while q and n < budget:
        x, y, path = q.popleft(); n += 1
        if x == y: continue
        kx, cx = L.node(x); ky, cy = L.node(y)
        if kx != ky: return n, path, kx[:2] if kx[0] != 'N' else 'N', ky[:2] if ky[0] != 'N' else 'N', x, y
        q.extend((a, b, path + (i,)) for i, (a, b) in enumerate(zip(cx, cy)))
    return ('agree', n)
if __name__ == "__main__":
   for l in open('pairs17.txt'):
      s1, s2 = l.strip().split(' | ')
      r = lazy_trace(p412(s1), p412(s2), 600)
      print(r[:4])
      if r[0] != 'agree':
          x, y = r[4], r[5]
          for z in (x, y):
              print('    ', show(z)[:120])
              for K in (120, 160, 240, 400):
                  print('       horizon', K, 'perm items', len(I.permanent_items(z, K)))
      I.reset()
