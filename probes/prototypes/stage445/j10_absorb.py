# 'absorbable': a targeted NON-head strategy (holes inert): repeatedly contract the leftmost-outermost S-redex
# S a1 a2 a3 with an unapplied residual in a1 or a2; success = a reduct with NO unapplied residual (UA false).
# Sound for C32's branch (a): every step is a marked step that never inspects Y (the redex head is S), so
# fill C y1 ->* fill C' y1, fill C y2 ->* fill C' y2 with C' applied-hole -> twin_fill_joinable.
import sys, json, time, resource
from j10_lib import *
from j10_live import counts


def step(st, u):
    """one targeted contraction inside u (leftmost-outermost), or None"""
    UA = st.UA
    if u < NATOMS or not UA[u]: return None
    h, a = st.spine(u); args = a[::-1]
    if h == S and len(args) >= 3 and (UA[args[0]] or UA[args[1]]):
        x, y, z = args[0], args[1], args[2]
        new = st.app(st.app(x, z), st.app(y, z))
        for w in args[3:]: new = st.app(new, w)
        return new
    for i, w in enumerate(args):
        r = step(st, w)
        if r is not None:
            new = h
            for j, w2 in enumerate(args): new = st.app(new, r if j == i else w2)
            return new
    return None


def absorbable(st, u, K=400):
    for k in range(K):
        if not st.UA[u]: return k
        r = step(st, u)
        if r is None: return None
        u = r
    return None if st.UA[u] else K


def main():
    lst, start, count, outf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    T = terms_all()
    rows = [l.rstrip('\n').split('\t') for l in open(lst)][start:start + count]
    t0 = time.time()
    with open(outf, 'a') as fh:
        for row in rows:
            s, tid, path = row[:3]
            st, o = trace_nodes(T[tid], path, 40)
            first = None; steps = None; err = None
            try:
                with D._deep():
                    for l, u in enumerate(o['U']):
                        r = absorbable(st, u)
                        if r is not None: first, steps = l + 1, r; break
            except Budget: err = 'nodes'
            except RecursionError: err = 'rec'
            fh.write(json.dumps(dict(set=s, tid=tid, path=path, outcome=o['outcome'], why=o['why'], levels=o['levels'],
                                     live_last=counts(st, o['U'][-1])[1], first_absorbable=first, k=steps, err=err)) + '\n')
            del st, o
    print('done', start, count, 'time %.1f' % (time.time() - t0),
          'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))


if __name__ == '__main__':
    main()
