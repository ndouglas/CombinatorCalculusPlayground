# block-position signatures for a twin candidate: blocks = Q_k (k >= 0), B = S (S (S Y)), S (S Y), S Y.  For every
# spine in every peel node and every final head-run stack entry (random walks), record (head class, #args, index,
# block kind) of each bare block argument; heads classified as S / Y / Q / B / ...  Blocks are atoms (not entered).
import sys, random
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
TW1 = 'S (S (S S) S) (S S S)'
ctx, pos, nw, depth = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
base = sys.argv[5] if len(sys.argv) > 5 else 'S (S (S (S Y))) (S (S S))'
rng = random.Random(3); out = Counter(); heads = Counter()

def decomp_spine(st, x, B):
    """spine with blocks as atoms: walk left until the left part is a block or an atom"""
    args = []
    while x >= NATOMS and x not in B:
        args.append(st.R[x]); x = st.L[x]
    return x, args[::-1]

def hcl(st, h, B):
    if h in B: return B[h][0]
    return {S: 'S', Y: 'Y'}.get(h, '?')

def walk_sigs(st, u, B, seen):
    stack = [u]
    while stack:
        x = stack.pop()
        if x in seen or x < NATOMS or x in B: continue
        seen.add(x)
        if not st.UA[x]: continue
        h, args = decomp_spine(st, x, B)
        heads[(hcl(st, h, B), len(args))] += 1
        for i, z in enumerate(args):
            if z in B or z == Y: out[(hcl(st, h, B), len(args), i, 'Y' if z == Y else B[z])] += 1
            else: stack.append(z)

for b in range(nw // 10):
    st = Store(1_500_000)
    with D._deep():
        term = st.parse(ctx.replace('H', '(' + TW1 + ')')); sub = at(st, term, pos); root = replace_at(st, term, pos, Y)
        T = st.parse('S (S S)'); Q = [st.parse(base)]
        for i in range(60): Q.append(st.app(T, Q[-1]))
        B = {q: 'Q' for q in Q}
        B[st.parse('S (S (S Y))')] = 'B'; B[st.parse('S (S Y)')] = 'B1'; B[st.parse('S Y')] = 'B2'
        seen = set()
        for _ in range(10):
            u = root
            for d in range(depth):
                if u in B or u == Y: out[('NODE', 0, 0, 'bare')] += 1; break
                if not st.UA[u]: break
                walk_sigs(st, u, B, seen)
                res = run(st, u, sub)
                for e in res['stk']:
                    if e in B: out[('STACK', 0, 0, B[e])] += 1
                    else: walk_sigs(st, e, B, seen)
                if res['stop'] == 'cap':
                    if absorbed(res): break
                    kids = KT.items(res, 8)
                elif res['stop'] == 'hnf':
                    kids = [a for a in reversed(res['stk']) if st.UA[a]]
                    for a in kids:
                        if a in B: out[('HNFARG', 0, 0, B[a])] += 1
                else: break
                if not kids: break
                u = rng.choice(kids)
    del st
for k, c in sorted(out.items(), key=lambda kv: -kv[1]): print('%8d %s' % (c, k))
