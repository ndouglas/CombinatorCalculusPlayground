# best-first search over S+delta reducts of C[Y], minimising unapplied-Y count
import heapq, random, sys
from sk2 import *
mode = sys.argv[1]
SIZECAP = int(sys.argv[2]); NODES = int(sys.argv[3])
seen = set(); heap = []
def push(t):
    if t in seen or size(t) > SIZECAP: return
    seen.add(t)
    u, a = ycount(t)
    key = (u, size(t)) if mode == 'u' else (u - a, size(t)) if mode == 'ua' else (size(t), u)
    heapq.heappush(heap, (key, len(seen), t))
push(CY)
best = None; hist = {}
n = 0
while heap and n < NODES:
    key, _, t = heapq.heappop(heap); n += 1
    u = ycount(t)[0]
    hist[u] = hist.get(u, 0) + 1
    if best is None or u < best[0]: best = (u, show(t)); print('new min unapplied', u, 'size', size(t), show(t)[:300], flush=True)
    if u == 0: print('FOUND all-applied reduct'); break
    for r in reductsD(t): push(r)
print('expanded', n, 'seen', len(seen), 'hist(min..)', sorted(hist.items())[:8])
