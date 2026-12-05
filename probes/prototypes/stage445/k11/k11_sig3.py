# Invariant I check for #6321 LR (blocks G, M_k as atoms): in every subterm spine of every peel node met by random
# walks AND of the final head-run stack entries, every bare block occurrence must be
#   (P1) the 1st argument of a block-headed spine, (P2) the 1st argument of a Y-spine with >= 2 args, or
#   (P3) the 2nd argument of a Y-spine whose 1st argument is a block;
# and Y must not occur bare outside blocks.  Counts the positions and the violations; also checks that no hnf
# argument / permanent item / peel node is a bare block.
import sys, random
from collections import Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT
nw, depth = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(9); pos = Counter(); viol = Counter(); ex = []

def dspine(st, x, B):
    args = []
    while x >= NATOMS and x not in B: args.append(st.R[x]); x = st.L[x]
    return x, args[::-1]

def check(st, u, B, seen):
    stack = [u]
    while stack:
        x = stack.pop()
        if x in seen or x < NATOMS or x in B: continue
        seen.add(x)
        if not st.UA[x]: continue
        h, args = dspine(st, x, B)
        hc = 'blk' if h in B else {S: 'S', Y: 'Y'}.get(h, '?')
        for i, z in enumerate(args):
            if z == Y: viol['bareY'] += 1; continue
            if z in B:
                ok = (hc == 'blk' and i == 0) or (hc == 'Y' and i == 0 and len(args) >= 2) or (hc == 'Y' and i == 1 and args[0] in B)
                pos[(hc, len(args) if len(args) < 4 else '4+', i)] += 1
                if not ok:
                    viol[(hc, len(args), i)] += 1
                    if len(ex) < 3: ex.append(st.show(x, 120))
            else: stack.append(z)

for b in range(nw // 10):
    st = Store(1_500_000)
    with D._deep():
        term = st.parse(T6321); sub = at(st, term, 'LR'); root = replace_at(st, term, 'LR', Y)
        A = Abbr(st, K=80); B = {A.G: 1}
        for m in A.M: B[m] = 1
        seen = set()
        for _ in range(10):
            res = run(st, root, sub); u = None
            # start from the first head reduct satisfying I: the root itself has Y bare (3 head steps)
            u = root; first = True
            for d in range(depth):
                if u in B or u == Y: viol['bare_node'] += 1; break
                if not st.UA[u]: break
                if not first: check(st, u, B, seen)
                res = run(st, u, sub)
                for e in res['stk']:
                    if e in B: pos[('final-stack-entry',)] += 1
                    else: check(st, e, B, seen)
                if res['stop'] == 'cap':
                    if absorbed(res): break
                    kids = KT.items(res, 8)
                    for c in kids:
                        if c in B: viol['bare_item'] += 1
                elif res['stop'] == 'hnf':
                    kids = [a for a in reversed(res['stk']) if st.UA[a]]
                    for a in kids:
                        if a in B: viol['bare_hnf_arg'] += 1
                else: break
                if not kids: break
                u = rng.choice(kids); first = False
    del st
print('positions of bare blocks:', dict(pos))
print('violations:', dict(viol), ex)
