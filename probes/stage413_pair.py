import sys
from stage412_conv_probe import S, terms, spine, head_step, show, leaves
from stage413_inf import nf, hnf, head_items, permanent_items, INF, conv
def parse(s):
    # parse "S (S S) S" style
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0
    def expr():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == 'S': a = S; pos += 1
            else: pos += 1; a = expr(); pos += 1
            t = a if t is None else (t, a)
        return t
    return expr()
def desc(t):
    n = nf(t)
    if n is not None: return "nf " + show(n)
    h = hnf(t)
    if h is not None: return "hnf " + show(h)
    return "NOHNF " + show(t)
if __name__ == '__main__':
  t = parse(sys.argv[1]); u = parse(sys.argv[2])
  for x in (t, u):
      print(show(x), "|", desc(x)[:160])
      if hnf(x) is None:
          print("   spine lengths:", [len(spine(y)) for y in head_items(x, 30)])
          for c in permanent_items(x, 200)[:8]: print("    perm:", desc(c)[:150])
      else:
          for c in spine(hnf(x)): print("    hnf arg:", desc(c)[:150])
  print("INF4 equal:", INF(t, 4) == INF(u, 4), " INF8 equal:", INF(t, 8, 240) == INF(u, 8, 240))
  print("conv fuel 48 depth 10:", conv(t, u, 48, 10))
