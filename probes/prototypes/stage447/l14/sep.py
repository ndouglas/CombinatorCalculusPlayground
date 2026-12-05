# L14: generic tree-automata-completion separator for CL(S) (adapted from V12 compl.py, generalised).
# Terms: 'S' or hash-consed tuples (f, a).  An abstraction alpha(K, E, W) maps a term to a value
#   (tag, trunc, flags): tag = the term itself if it is in the exact set E (else None);
#   trunc = depth-K truncation of the term (watched terms W[i] are replaced by the atom 'W<i>');
#   flags = bitmask: bit i set iff the term contains an UNAPPLIED occurrence of W[i] (not in function position).
# Completion (Genet style, fixed abstraction): start from the runs of t1, t2; for every S-configuration
#   S qx qy qz -> q with no contractum run x z (y z) -> q, add (a, b) -> q where a in delta(qx, qz), b in delta(qy, qz)
#   (creating alpha-natural targets when delta(qx, qz) is empty).  Terminates (finite value set); caps on states,
#   transitions, wall time.  Then product reachability; SEPARATED iff (q1, q2) not reachable.
# Every SEPARATED verdict is re-verified by check() (independent loop: runs, closedness, reach closure).
import sys, time
sys.setrecursionlimit(100000)
_tab = {}
def A(f, a):
    k = (f, a); r = _tab.get(k)
    if r is None: _tab[k] = k; r = k
    return r
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]
    def seq():
        t = None
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            tk = toks[pos[0]]; pos[0] += 1
            if tk == '(':
                x = seq(); pos[0] += 1
            else: x = tk
            t = x if t is None else A(t, x)
        return t
    return seq()
def conv412(t):
    """stage412 format (0 = S, pairs) -> ours"""
    if t == 0: return 'S'
    return A(conv412(t[0]), conv412(t[1]))
def show(t):
    if isinstance(t, str): return t
    f, a = t; sa = show(a)
    if not isinstance(a, str): sa = '(' + sa + ')'
    return show(f) + ' ' + sa
def subterms(t, acc):
    st = [t]
    while st:
        u = st.pop()
        if u in acc: continue
        acc.add(u)
        if not isinstance(u, str): st.append(u[0]); st.append(u[1])
    return acc
def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])
def is_redex(t):
    return (not isinstance(t, str)) and (not isinstance(t[0], str)) and (not isinstance(t[0][0], str)) and t[0][0][0] == 'S'
def contract(t):
    x = t[0][0][1]; y = t[0][1]; z = t[1]
    return A(A(x, z), A(y, z))
def is_nf(t):
    if isinstance(t, str): return True
    if is_redex(t): return False
    return is_nf(t[0]) and is_nf(t[1])
def reducts(t):
    out = []
    if isinstance(t, str): return out
    if is_redex(t): out.append(contract(t))
    f, a = t
    for f2 in reducts(f): out.append(A(f2, a))
    for a2 in reducts(a): out.append(A(f, a2))
    return out

class Cap(Exception): pass

class Abs:
    def __init__(self, K, E, W):
        self.K = K; self.E = E; self.W = list(W); self.Wi = {w: i for i, w in enumerate(self.W)}
    def cut(self, tr, k):
        if k == 0: return '*'
        if isinstance(tr, str): return tr
        return (self.cut(tr[0], k - 1), self.cut(tr[1], k - 1))
    def leaf(self):
        tag = 'S' if 'S' in self.E else None
        i = self.Wi.get('S')
        return (tag, 'W%d' % i if i is not None else 'S', (1 << i) if i is not None else 0)
    def app(self, p, q):
        tp, trp, fp = p; tq, trq, fq = q
        tag = None
        if tp is not None and tq is not None:
            c = A(tp, tq)
            if c in self.E: tag = c
        i = self.Wi.get(tag) if tag is not None else None
        tr = ('W%d' % i) if i is not None else self.cut((trp, trq), self.K)
        bp = (1 << self.Wi[tp]) if (tp is not None and tp in self.Wi) else 0
        f = fq | (fp & ~bp) | ((1 << i) if i is not None else 0)
        return (tag, tr, f)

def complete(t1, t2, ab, maxst=3000, maxtr=30000, tmax=120, maxcf=1_000_000):
    """worklist completion: each S-configuration is examined once, when its last transition appears"""
    t0 = time.time()
    D = {}; R = {}; F = {}; states = set(); work = []; ntr = [0]; ncf = [0]
    def addT(p, q, r):
        s = D.setdefault((p, q), set())
        if r in s: return
        s.add(r); R.setdefault(r, set()).add((p, q)); F.setdefault(p, set()).add((q, r))
        states.update((p, q, r)); ntr[0] += 1; work.append((p, q, r))
    I = {}; V = []
    def sid(v):
        i = I.get(v)
        if i is None: i = I[v] = len(V); V.append(v)
        return i
    def nat(p, q): return sid(ab.app(V[p], V[q]))
    SV = sid(ab.leaf()); states.add(SV)
    def val(t):
        if isinstance(t, str): return SV
        p = val(t[0]); q = val(t[1]); r = nat(p, q); addT(p, q, r); return r
    q1 = val(t1); q2 = val(t2)
    def fix(qx, qy, qz, q):
        ncf[0] += 1
        r1s = D.get((qx, qz))
        if not r1s: addT(qx, qz, nat(qx, qz)); r1s = D[(qx, qz)]
        r2s = D.get((qy, qz))
        if not r2s: addT(qy, qz, nat(qy, qz)); r2s = D[(qy, qz)]
        for a in r1s:
            for b in r2s:
                if q in D.get((a, b), ()): return
        addT(min(r1s), min(r2s), q)
    it = 0
    while work:
        a, b, r = work.pop(); it += 1
        if (it & 255) == 0:
            if len(states) > maxst or ntr[0] > maxtr or ncf[0] > maxcf:
                raise Cap('states %d trans %d configs %d' % (len(states), ntr[0], ncf[0]))
            if time.time() - t0 > tmax: raise Cap('time')
        cfs = []
        if a == SV:                      # bottom: (SV, qx) -> p2
            for (qy, p1) in list(F.get(r, ())):
                for (qz, q) in list(F.get(p1, ())): cfs.append((b, qy, qz, q))
        for (p3, qx) in list(R.get(a, ())):   # middle: (p2, qy) -> p1 with p2 = a
            if p3 != SV: continue
            for (qz, q) in list(F.get(r, ())): cfs.append((qx, b, qz, q))
        for (p2, qy) in list(R.get(a, ())):   # top: (p1, qz) -> q with p1 = a
            for (p3, qx) in list(R.get(p2, ())):
                if p3 == SV: cfs.append((qx, qy, b, r))
        for c in cfs: fix(*c)
    return D, SV, q1, q2, len(states), ntr[0], it

def reach_pairs(D, SV, tmax=120):
    t0 = time.time()
    byfirst = {}
    for (a, b), rs in D.items():
        byfirst.setdefault(a, []).append((b, rs))
    reach = {(SV, SV)}; work = [(SV, SV)]
    # pair (a,a2) can combine with (b,b2) as left or right child
    while work:
        if time.time() - t0 > tmax: raise Cap('reach time')
        x = work.pop()
        lst = list(reach)
        for (l, r) in [(x, y) for y in lst] + [(y, x) for y in lst]:
            (a, a2), (b, b2) = l, r
            rs = D.get((a, b)); rs2 = D.get((a2, b2))
            if not rs or not rs2: continue
            for c in rs:
                for c2 in rs2:
                    if (c, c2) not in reach: reach.add((c, c2)); work.append((c, c2))
    return reach

def runs(D, SV, t):
    if isinstance(t, str): return {SV}
    P = runs(D, SV, t[0]); Q = runs(D, SV, t[1])
    out = set()
    for p in P:
        for q in Q: out |= D.get((p, q), set())
    return out

def check(D, SV, q1, q2, t1, t2):
    """independent re-check: runs, closedness under the S rule, reach closure and disjointness"""
    if q1 not in runs(D, SV, t1) or q2 not in runs(D, SV, t2): return 'run-fail'
    if any(r == SV for rs in D.values() for r in rs): return 'leaf-target'
    trans = [(a, b, r) for (a, b), rs in D.items() for r in rs]
    by_r = {}
    for a, b, r in trans: by_r.setdefault(r, []).append((a, b))
    for (p1, qz, q) in trans:
        for (p2, qy) in by_r.get(p1, ()):
            for (p3, qx) in by_r.get(p2, ()):
                if p3 != SV: continue
                ok = any(q in D.get((a, b), ()) for a in D.get((qx, qz), ()) for b in D.get((qy, qz), ()))
                if not ok: return 'not-closed'
    # reach: least fixpoint by naive iteration
    reach = {(SV, SV)}; ch = True
    while ch:
        ch = False; L = list(reach)
        for (a, a2) in L:
            for (b, b2) in L:
                for c in D.get((a, b), ()):
                    for c2 in D.get((a2, b2), ()):
                        if (c, c2) not in reach: reach.add((c, c2)); ch = True
    if (q1, q2) in reach: return 'not-disjoint'
    return 'OK'

def nf_subterms_only_one(t1, t2):
    s1 = subterms(t1, set()); s2 = subterms(t2, set())
    return sorted([u for u in (s1 ^ s2) if not isinstance(u, str) and is_nf(u)], key=lambda u: -size(u))

def ladder(t1, t2, maxst=3000, tmax=60, verbose=False, levels=None):
    """try abstractions in increasing strength; return (verdict, level, info)"""
    E = subterms(t1, set()) | subterms(t2, set())
    Wd = nf_subterms_only_one(t1, t2)[:6]
    Wall = sorted([u for u in E if not isinstance(u, str) and is_nf(u)], key=lambda u: -size(u))[:8]
    L = [('K1', 1, E, []), ('K2', 2, E, []), ('K1W', 1, E, Wd), ('K2W', 2, E, Wd), ('K3', 3, E, []),
         ('K3W', 3, E, Wd), ('K4W', 4, E, Wd),
         ('K2Wall', 2, E, Wall), ('K3Wall', 3, E, Wall)]
    if levels: L = [x for x in L if x[0] in levels]
    log = []
    for name, K, EE, W in L:
        if name.endswith('W') and not W: continue
        if name.endswith('Wall') and not Wall: continue
        ab = Abs(K, EE, W)
        try:
            D, SV, q1, q2, ns, nt, it = complete(t1, t2, ab, maxst=maxst, tmax=tmax)
            if q1 == q2: log.append((name, 'same-state', ns, nt)); continue
            rp = reach_pairs(D, SV, tmax=tmax)
        except Cap as e:
            log.append((name, 'cap:' + str(e))); continue
        except RecursionError:
            log.append((name, 'recursion')); continue
        if (q1, q2) in rp:
            log.append((name, 'merged', ns, nt)); continue
        ck = check(D, SV, q1, q2, t1, t2)
        log.append((name, 'SEPARATED', ns, nt, ck))
        return 'SEP' if ck == 'OK' else 'BUG:' + ck, name, log
    return 'FAIL', None, log
