from base import *
import sys
def hnf(t, cap=300, szcap=200000):
    for k in range(cap):
        v = head_step(t)
        if v is None: return t
        if size(v) > szcap: return None
        t = v
    return None
seen = set(); diffs = []
def cmp(t, u, path, d):
    if t == u or (t, u) in seen: return
    seen.add((t, u))
    ht, hu = hnf(t), hnf(u)
    if ht is None or hu is None:
        diffs.append((path, 'NOHNF' if ht is None else 'hnf/%d' % len(spine(ht)), 'NOHNF' if hu is None else 'hnf/%d' % len(spine(hu)), t, u)); return
    a, b = spine(ht), spine(hu)
    if len(a) != len(b):
        diffs.append((path, 'arity', len(a), len(b), t, u)); return
    if d == 0: return
    for i, (x, y) in enumerate(zip(a, b)): cmp(x, y, path + (i,), d - 1)
if __name__ == "__main__":
  P = [l.strip().split(' | ') for l in open('pairs17.txt')]
  for i, (s1, s2) in enumerate(P):
      seen.clear(); diffs.clear()
      cmp(parse(s1), parse(s2), (), 30)
      print('#', i, s1, '|', s2, ':', len(diffs), 'frontier nodes')
      kinds = {}
      for dd in diffs:
          kinds[(dd[1], dd[2])] = kinds.get((dd[1], dd[2]), 0) + 1
      print('   kinds', kinds, ' min depth', min(len(dd[0]) for dd in diffs))
      for dd in sorted(diffs, key=lambda x: len(x[0]))[:3]:
          print('   ', dd[0], dd[1], dd[2], '\n      L:', show(dd[3])[:150], '\n      R:', show(dd[4])[:150])
