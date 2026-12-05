# k11_sig: positions of block occurrences (G, M_k) and of bare Y in every node of the peel tree (BFS) and in sampled
# head-run reducts: signature = (spine head class, #spine args, index of the block among them)
import sys, re, json, time, resource
from collections import deque, Counter
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
import k11_tree as KT

def blockset(A):
    B = {A.G: 'G'}
    for m in A.M: B[m] = 'M'
    return B

def hclass(st, h, B):
    if h in B: return B[h]
    if h == S: return 'S'
    if h == Y: return 'Y'
    return '?'

def sigs(st, u, B, out, seen):
    """walk u; a block occurrence or bare Y as an argument of a spine -> signature; do not descend into blocks"""
    stack = [u]
    while stack:
        x = stack.pop()
        if x in seen or x < NATOMS or x in B: continue
        seen.add(x)
        if not st.UA[x]: continue
        h, a = st.spine(x); args = a[::-1]
        # the spine head may itself be a block (applied: safe)
        for i, z in enumerate(args):
            if z in B or z == Y:
                out[(hclass(st, h, B), len(args), i, 'Y' if z == Y else B[z])] += 1
            else: stack.append(z)

def main():
    t, pos, dm, nm = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    st = Store(1_500_000)
    out = Counter(); top = Counter()
    with D._deep():
        term = st.parse(t); sub = at(st, term, pos); root = replace_at(st, term, pos, Y)
        A = Abbr(st); B = blockset(A)
        q = deque([(root, 0)]); seen = {root}; n = 0
        while q:
            u, d = q.popleft(); n += 1
            if n > nm: break
            if u in B or u == Y: top['BARE ' + A.show(u)] += 1; continue
            sigs(st, u, B, out, set())
            h, a = st.spine(u); top[(hclass(st, h, B), len(a))] += 1
            if counts(st, u)[1] == 0: continue
            res = run(st, u, sub)
            # also signatures of the head-run final stack entries
            for e in res['stk']: 
                if e in B: out[('STACK', 0, 0, B[e])] += 1
                else: sigs(st, e, B, out, set())
            if res['stop'] == 'cap':
                if absorbed(res): continue
                kids = KT.items(res, 12)
            elif res['stop'] == 'hnf':
                kids = [x for x in reversed(res['stk']) if st.UA[x]]
                for x in kids:
                    if x in B or x == Y: top['HNFARG ' + A.show(x)] += 1
            else: top['stop ' + res['stop']] += 1; continue
            if d < dm:
                for c in kids:
                    if c not in seen: seen.add(c); q.append((c, d + 1))
    print('nodes', n)
    print('node head classes', dict(top.most_common()))
    for k, c in sorted(out.items(), key=lambda kv: -kv[1]): print('%7d %s' % (c, k))
    print('peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
main()
