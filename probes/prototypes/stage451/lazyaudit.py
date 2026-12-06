from lazyfix import fixed
from lazy413 import *
c = {}
for l in open('/Users/nathan/Projects/CombinatorCalculusPlayground/probes/prototypes/stage449/refuted12.txt'):
    if l.startswith('#') or 'inf-differs' not in l: continue
    s1, s2 = l.split(' | ')[:2]
    r = fixed(p412(s1), p412(s2), 600)[0]; I.reset()
    c[r] = c.get(r, 0) + 1
print('refuted12 inf-differs rows under the prefix-fixed compare:', c)
