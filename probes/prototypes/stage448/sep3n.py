# n16 (3): the "INF-prefix type + residual summary" separator, as a decomposition test on the Stage 447 sets.
# descend(t, u): head-normalise both (the depth-n INF prefix, read off by recorded head steps); different hnf arity ->
# a shape automaton; equal arity -> recurse into differing components (depth <= D), lifting a component certificate
# through the hnf layer (stage447_sep.lift). At a LEAF (a pair where descent stops: hnf-vs-noHnf within the cap, or
# both head-divergent within the cap) the residual summary is G0 only (origin naming: states = exact subterms + one
# fresh pair per initial target state). Every certificate goes through stage447_sep.check.
import sys, time, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as P

CAP, MAXSIZE, D, NODES = 3000, 20000, 12, 400

def g0(a, b, tmax=5.0):
    bud = P.Budget()._replace(tmax=tmax)
    return P.separate(a, b, bud, (0,), ())

def lift_app(cert, steps_t, steps_u):
    """function-part separation lifted through one application (argument arbitrary); check() decides validity"""
    sv, n = cert.sv, cert.nstates
    trans, U, n = P._with_universal(list(cert.trans), sv, n)
    Q1, Q2 = n, n + 1; n += 2
    trans += [(cert.q1, sv, Q1), (cert.q1, U, Q1), (cert.q2, sv, Q2), (cert.q2, U, Q2)]
    C = P._Completion(10**9, 10**9, 10**9, 1e9)
    for (a, b, r) in trans: C.add(a, b, r)
    return P.Cert(sv, tuple(sorted(set(trans))), tuple(sorted(C.common_pairs(sv))), Q1, Q2,
                  tuple(steps_t) + tuple('L' + p for p in cert.steps_t),
                  tuple(steps_u) + tuple('L' + p for p in cert.steps_u), cert.level + '^app', n)

def hsteps(a, k):
    st = []
    for _ in range(k):
        h, args = P.spine(a)
        if len(args) < 3 or P.size(a) > MAXSIZE: break
        p = 'L' * (len(args) - 3); a = P.step_at(a, p); st.append(p)
    return a, st

def split(a):
    """a head reduct E c with E judged head-divergent (head_normalise(E) capped): the stable top split of the INF"""
    for k in (0, 4, 16, 64):
        a2, st = hsteps(a, k)
        if a2 == P.S: return None
        E = a2[0]
        if P.head_normalise(E, CAP, MAXSIZE)[0] is None:
            return a2, st
    return None

def descend(t, u, leaf):
    # iterative deepening over the INF-prefix depth (shallowest difference first)
    for lim in (1, 2, 3, 4, 6, 8, 12):
        c, info = descend1(t, u, leaf, lim)
        if c is not None: return c, info
    return c, info

def descend1(t, u, leaf, D):
    info = {'leaves': [], 'depth': 0}
    nodes = [0]
    def at_leaf(kind, a, b, depth, sa=(), sb=()):
        c = g0(a, b) if leaf else None
        info['leaves'].append((kind, depth, c is not None))
        if c is not None and (sa or sb):
            c = c._replace(steps_t=tuple(sa) + c.steps_t, steps_u=tuple(sb) + c.steps_u)
        return c
    def go(a, b, depth):
        if a == b or nodes[0] >= NODES: return None
        nodes[0] += 1
        info['depth'] = max(info['depth'], depth)
        ha, sa = P.head_normalise(a, CAP, MAXSIZE)
        hb, sb = P.head_normalise(b, CAP, MAXSIZE)
        if (ha is None) != (hb is None):
            return at_leaf('hnf-vs-div', a, b, depth)
        if ha is None:
            if depth < D:
                pa, pb = split(a), split(b)
                if pa and pb:
                    (a2, s1), (b2, s2) = pa, pb
                    if a2[0] != b2[0]:
                        c = go(a2[0], b2[0], depth + 1)
                        if c is not None:
                            c2 = lift_app(c, s1, s2)
                            if P.check(c2, t if False else a, b):
                                return c2
                            info['leaves'].append(('lift-rejected', depth, False))
            return at_leaf('both-div', a, b, depth)
        aa, ab = P.spine(ha)[1], P.spine(hb)[1]
        if len(aa) != len(ab):
            info['leaves'].append(('shape', depth, True))
            return P.shape_cert(len(aa), len(ab), sa, sb)
        for i, (x, y) in enumerate(zip(aa, ab)):
            if x == y or depth >= D: continue
            c = go(x, y, depth + 1)
            if c is not None:
                return P.lift(c, len(aa), i, sa, sb)
        return at_leaf('hnf-node', ha, hb, depth, sa, sb)
    c = go(t, u, 0)
    return c, info

def main():
    sets = sys.argv[1].split(',')
    out = open(sys.argv[2], 'a')
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    for name in sets:
        rows = P.read_set(name)[:lim]
        for i, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            c, info = descend(t, u, False)
            phase = 'inf-prefix'
            if c is None:
                c, info = descend(t, u, True); phase = 'prefix+G0'
            ok = None
            how = 'none'
            if c is not None:
                ok = P.check(c, t, u)
                kinds = [k for (k, d, s) in info['leaves'] if s]
                how = kinds[-1] if kinds else '?'
            rec = {'phase': phase if c is not None else None, 'set': name, 'i': i, 'lab': lab, 'sep': c is not None, 'check': ok, 'how': how,
                   'leaves': info['leaves'], 'depth': info['depth'],
                   'states': c.nstates if c is not None else None, 'sec': round(time.time() - t0, 2)}
            out.write(json.dumps(rec) + '\n'); out.flush()
            if c is not None and not ok:
                print('CHECK FAILURE', name, i, file=sys.stderr)

main()
