# (C) per-copy: along the level-1 head run of t with Y planted, after the first carrying permanent item,
# do unapplied residual copies remain in the OPERATOR part (head + stack entries not permanent within the window)?
# The operator UA count reaching 0 at a checkpoint means: every copy is applied (gone) or sits in a permanent item
# (copies are never created from none: UA_absorbing; permanent items are never consumed), i.e. per-copy exposure.
import sys, json, time, resource
from j10_lib import *
from j10_live import counts

CKS = (100, 250, 500, 1000, 1500, 2000, 2500)
N = 3000


def run_snap(st, t, yreal, n=N):
    UA = st.UA
    h, a = st.spine(t)
    stk = list(a)
    yh, ya = st.spine(yreal)
    Ls = []; snaps = {}; k = 0; stop = 'cap'
    while k < n:
        if h == Y:
            if not stk: stop = 'Ybare'; break
            for x in ya: stk.append(x)
            h = yh; continue
        if h != S: stop = 'vhead'; break
        L = len(stk)
        if L < 3: stop = 'hnf'; break
        if k in CKS: snaps[k] = list(stk)
        Ls.append(L)
        x = stk.pop(); y = stk.pop(); z = stk.pop()
        stk.append(st.app(y, z)); stk.append(z)
        hx, ax = st.spine(x); stk.extend(ax); h = hx
        k += 1
    return Ls, snaps, stop, k


def analyse(st, t, pos):
    term = st.parse(t)
    sub = at(st, term, pos)
    node = replace_at(st, term, pos, Y)
    Ls, snaps, stop, n = run_snap(st, node, sub)
    out = {}
    if stop != 'cap': return dict(stop=stop)
    SM = [1 << 60] * (n + 1)
    for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
    first_perm = None
    for k in CKS:
        if k not in snaps: continue
        stk = snaps[k]; m = SM[k]
        perm = [x for i, x in enumerate(stk) if i <= m - 4]
        oper = [x for i, x in enumerate(stk) if i > m - 4]
        pc = [counts(st, x) for x in perm]; oc = [counts(st, x) for x in oper]
        out[k] = dict(perm_ua=sum(c for c, _ in pc), perm_live=sum(l for _, l in pc), perm_carry=sum(1 for c, _ in pc if c),
                      op_ua=sum(c for c, _ in oc), op_live=sum(l for _, l in oc), op_len=len(oper))
    return dict(stop=stop, ck=out)


def main():
    kind, path, start, count, outf = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    terms = D.load(kind, SP + '/' + path)[start:start + count]
    t0 = time.time()
    with open(outf, 'a') as fh:
        for tid, t in terms:
            for p, ys in D.runs_of(t):
                st = Store()
                with D._deep():
                    try: r = analyse(st, t, p)
                    except Budget: r = dict(stop='nodes')
                r.update(set=kind, tid=tid, path=p)
                fh.write(json.dumps(r) + '\n')
                del st
    print('done', kind, start, count, 'time %.1f' % (time.time() - t0),
          'peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))


if __name__ == '__main__':
    main()
