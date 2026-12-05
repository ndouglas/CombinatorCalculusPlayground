# convertible controls: (t, r) with r a reduct of t after k random any-position steps (t: <= 11-leaf terms, sampled,
# plus candidate-1 sides and twin-applied contexts); also (r1, r2) two different random reducts of the same t.
import sys, random
from sep import parse, show, reducts, size, A
import sep
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
from stage412_conv_probe import terms
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
def walk(t, k):
    for _ in range(k):
        rs = reducts(t)
        if not rs: break
        t = random.choice(rs)
        if size(t) > 120: break
    return t
pool = [sep.conv412(t) for n in range(6, 12) for t in random.sample(terms(n), min(60, len(terms(n))))]
pool += [parse('S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))'), parse('S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))')]
n = 0
for t in pool:
    if not reducts(t): continue
    r1 = walk(t, random.randint(1, 8)); r2 = walk(t, random.randint(1, 8))
    if r1 != t: print(show(t), '|', show(r1), '|', 'ctrl:t-vs-reduct'); n += 1
    if r1 != r2: print(show(r1), '|', show(r2), '|', 'ctrl:two-reducts'); n += 1
