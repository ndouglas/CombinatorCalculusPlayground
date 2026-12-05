# joinability probe for C[twin_1] vs C[twin_2]: both differ only in unapplied twin copies, so a common reduct
# needs (up to coincidence) a reduct of the marked term C[Y] with NO unapplied copy (Y x -> twinN x the derived rule,
# valid for both twins).  Two strategies, tracking U = number of unapplied Y occurrences (tree count):
#   (GK) repeated parallel reduction (every redex, inner-first then outer), until the node cap;
#   (BEAM) best-first over single steps at any position (first 300 redexes per term), beam width W, depth D,
#          minimising U then size.
import sys, time, resource
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *
TW1 = 'S (S (S S) S) (S S S)'

def twinN(st, x):
    Sx = st.app(S, x)
    W = st.app(st.app(x, Sx), st.app(Sx, Sx))
    xW = st.app(x, W)
    return st.app(xW, st.app(xW, st.app(st.app(S, x), W)))

def rebuild(st, h, args):
    for a in args: h = st.app(h, a)
    return h

def par(st, t, memo):
    if t < NATOMS: return t
    r = memo.get(t)
    if r is not None: return r
    h, a = st.spine(t); args = [par(st, x, memo) for x in a[::-1]]
    if h == S and len(args) >= 3:
        x, y, z = args[:3]; r = rebuild(st, st.app(st.app(x, z), st.app(y, z)), args[3:])
    elif h == Y and len(args) >= 1:
        r = rebuild(st, twinN(st, args[0]), args[1:])
    else: r = rebuild(st, h, args)
    memo[t] = r; return r

def steps(st, t, cap=300):
    """all single-step reducts (any position), up to cap"""
    out = []
    def go(u, wrap):
        if len(out) >= cap or u < NATOMS: return
        h, a = st.spine(u); args = a[::-1]
        if h == S and len(args) >= 3:
            x, y, z = args[:3]; out.append(wrap(rebuild(st, st.app(st.app(x, z), st.app(y, z)), args[3:])))
        elif h == Y and len(args) >= 1:
            out.append(wrap(rebuild(st, twinN(st, args[0]), args[1:])))
        for i, x in enumerate(args):
            if x >= NATOMS and (st.UA[x] or True):
                go(x, (lambda i: lambda v: wrap(rebuild(st, h, args[:i] + [v] + args[i + 1:])))(i))
    go(t, lambda v: v)
    return out

def U(st, t): return counts(st, t)[0]

def main():
    ctx, pos, mode = sys.argv[1], sys.argv[2], sys.argv[3]
    st = Store(3_000_000)
    with D._deep():
        term = st.parse(ctx.replace('H', '(' + TW1 + ')')); t = replace_at(st, term, pos, Y)
        try:
            if mode == 'gk':
                for r in range(40):
                    print('GK round %d  U=%d  size=%d' % (r, U(st, t), st.SZ[t]), flush=True)
                    if U(st, t) == 0: print('ALL COPIES APPLIED'); break
                    t = par(st, t, {})
            else:
                W, Dp = int(sys.argv[4]), int(sys.argv[5])
                beam = [t]; seen = {t}; best = U(st, t)
                for d in range(Dp):
                    cand = []
                    for b in beam:
                        for v in steps(st, b):
                            if v not in seen: seen.add(v); cand.append((U(st, v), st.SZ[v], v))
                    if not cand: print('no successors'); break
                    cand.sort(); beam = [c[2] for c in cand[:W]]
                    best = min(best, cand[0][0])
                    print('BEAM depth %d  min U %d (size %d)  beam U %s' % (d + 1, cand[0][0], cand[0][1], [c[0] for c in cand[:W]]), flush=True)
                    if cand[0][0] == 0: print('ALL COPIES APPLIED at depth', d + 1); break
        except Budget: print('store cap')
    print('peak RSS %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
if __name__ == '__main__':
    main()
