# k11_twcensus: every S-context C with n leaves (n-1 S leaves + one hole, the hole a RIGHT child = unapplied) is
# filled with twin_1; if C[twin_1] is head-divergent (3,000 head steps), run the canonical peel recursion (j10_lib
# trace_nodes, Y = the twin_1 occurrence, unmarked by twin_1's real reduction) to LEVELS levels.
# usage: k11_twcensus.py N START COUNT OUT
import sys, json, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
TW1 = 'S (S (S S) S) (S S S)'
LEVELS = 40

def trees(n):
    """(string, [paths of right-child leaves]) for every binary tree with n leaves; leaves named by 'X'"""
    memo = {}
    def go(k):
        if k in memo: return memo[k]
        if k == 1: memo[1] = [('X', [''])]; return memo[1]
        out = []
        for j in range(1, k):
            for ls, lp in go(j):
                for rs, rp in go(k - j):
                    out.append((ls + ' ' + ('(' + rs + ')' if k - j > 1 else rs), ['L' + p for p in lp] + ['R' + p for p in rp]))
        memo[k] = out; return out
    return go(n)

def contexts(n):
    for s, paths in trees(n):
        toks = s.split('X')
        for idx, p in enumerate(paths):
            if not p.endswith('R'): continue
            parts = []
            for i, tk in enumerate(toks[:-1]):
                parts.append(tk); parts.append('(' + TW1 + ')' if i == idx else 'S')
            parts.append(toks[-1])
            yield ''.join(parts), p, ''.join(tk + ('H' if i == idx else 'S') for i, tk in enumerate(toks[:-1])) + toks[-1]

def main():
    n, start, count, outf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    allc = list(contexts(n))[start:start + count]
    t0 = time.time(); nd = 0
    with open(outf, 'a') as fh:
        for t, p, cs in allc:
            st = Store(200_000)
            try:
                r = run(st, st.parse(t), S)
            except Budget:
                fh.write(json.dumps(dict(ctx=cs, path=p, div='store')) + '\n'); continue
            if r['stop'] != 'cap':
                continue
            nd += 1
            del st
            st, o = trace_nodes(t, p, LEVELS)
            fh.write(json.dumps(dict(ctx=cs, path=p, div=True, outcome=o['outcome'], why=o['why'], levels=o['levels'],
                                     shape=o.get('shape'), peel=o.get('peel'),
                                     live_last=counts(st, o['U'][-1])[1] if o['U'] else None)) + '\n')
            del st, o
    print('done n=%d %d..%d divergent %d time %.1f peak RSS %.0f MB' % (n, start, start + len(allc), nd, time.time() - t0,
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))

if __name__ == '__main__':
    main()
