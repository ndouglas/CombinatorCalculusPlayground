# rerun level-cap runs to <= 40 levels; per run: outcome, level sizes, and the template analysis of the level nodes
import sys, json, time, resource
from j10_lib import *
from j10_tmpl import LGG, same_skeleton, contains
from j10_live import counts
import j10_an2

PMAX = 10
SZCAP = 10 ** 6


def same_ctx(st, b1, a1, b2, a2):
    """b1 with a1 marked vs b2 with a2 marked: same context (parallel walk; a1 <-> a2)?"""
    seen = set(); stack = [(b1, b2)]; hit = False
    while stack:
        x, y = stack.pop()
        if (x, y) in seen: continue
        seen.add((x, y))
        if x == a1 or y == a2:
            if not (x == a1 and y == a2): return False
            hit = True; continue
        if x < NATOMS or y < NATOMS:
            if x != y: return False
            continue
        stack.append((st.L[x], st.L[y])); stack.append((st.R[x], st.R[y]))
    return hit


def analyse(st, U):
    n = len(U)
    res = dict(best=None)
    if n < 4: return res
    if any(st.SZ[u] > SZCAP for u in U): res['skip'] = 'size'; return res
    L = {}
    def lg(i, j):
        if (i, j) not in L:
            g = LGG(st); r = g.gen(U[i], U[j]); L[(i, j)] = (g, r)
        return L[(i, j)]
    for p in range(1, PMAX + 1):
        # smallest k0 such that for all k >= k0 with k+2p <= n-1 skeleton(k,k+p) == skeleton(k+p,k+2p); >= 2 checks
        ks = list(range(0, n - 2 * p))
        if len(ks) < 2: break
        ok = [same_skeleton(*lg(k, k + p), *lg(k + p, k + 2 * p)) for k in ks]
        k0 = None
        for k in range(len(ks) - 1, -1, -1):
            if ok[k]: k0 = k
            else: break
        if k0 is None or len(ks) - k0 < 2: continue
        # tail facts
        holes = []; grow = []; iterated = []; skel = []
        for k in range(k0, n - p):
            g, r = lg(k, k + p); holes.append(len(g.holes))
            skel.append(g.size(r))
            grow.append(all(contains(st, b, a) for (a, b) in g.holes))
        for k in range(k0, n - 2 * p):
            g1, _ = lg(k, k + p); g2, _ = lg(k + p, k + 2 * p)
            # pair holes via the skeleton bijection order: holes are numbered in generation order, which matches
            h1 = sorted(g1.holes.items(), key=lambda kv: kv[1]); h2 = sorted(g2.holes.items(), key=lambda kv: kv[1])
            it = len(h1) == len(h2) and all(contains(st, b, a) and contains(st, d, c) and same_ctx(st, b, a, d, c)
                                             for ((a, b), _), ((c, d), _) in zip(h1, h2))
            iterated.append(it)
        res['best'] = dict(p=p, k0=k0 + 1, checks=len(ks) - k0, holes=holes, skel=skel, grow=all(grow),
                           grow_frac=sum(grow) / len(grow), iterated=all(iterated) if iterated else None,
                           iter_frac=(sum(iterated) / len(iterated)) if iterated else None)
        break
    return res


def main():
    lst, start, count, out, levels = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    assert count <= 200
    T = terms_all()
    rows = [l.rstrip('\n').split('\t') for l in open(lst)][start:start + count]
    t0 = time.time()
    with open(out, 'a') as fh:
        for s, tid, path in rows:
            t1 = time.time()
            st, o = trace_nodes(T[tid], path, levels)
            with D._deep():
                an = analyse(st, o['U'])
                a2 = j10_an2.analyse2(st, o['U'], same_ctx) if len(o['U']) >= 6 and max(st.SZ[u] for u in o['U']) < 10 ** 6 else None
                lc = [counts(st, u) for u in o['U']]
            rec = dict(set=s, tid=tid, path=path, outcome=o['outcome'], why=o['why'], levels=o['levels'],
                       usz=[st.SZ[u] for u in o['U']], csz=[st.SZ[c] for c in o['C']], K=''.join(o['K']),
                       shapes=[m['shape'] for m in o['M']], copies=[m['copies'] for m in o['M']],
                       nodes=len(st.L), an=an, lc=lc, a2=({k: v for k, v in a2.items() if k != 'per'} if a2 else None), sec=round(time.time() - t1, 2))
            fh.write(json.dumps(rec) + '\n'); fh.flush()
            del st, o
    print('done', start, count, 'time %.1f' % (time.time() - t0),
          'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))


if __name__ == '__main__':
    main()
