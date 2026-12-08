# Stage 469: the <= 11-leaf head-divergent census with CERTIFIED kinds -- R31 (notes §60) made exact.
#
# R31 compared the kinds of the permanent items of two head-divergent terms position by position FROM THE OUTSIDE
# (CrossStream.outer_pair: shift 0); 72.89 % of its 8,370,186 pairs were separated only in-window. Stage 468's BEKW
# automaton (HnfAut.st, 35 states, 34 = INF) removes every window:
#
#   * a spine prefix in state 34 is head-divergent (HnfAut.noHnf_of_st), so the items outside it are PERMANENT and
#     outer_pair pairs them -- no observation over a window;
#   * the state of an item is a conversion invariant (HnfAut.st_conv), computed, not budgeted.
#
# Lean schema (Universality/HnfSep.lean): t ->* H.xs, u ->* H'.ys, st H = st H' = 34 and the i-th outside items a, b
# separated by one of
#   'st'     st a != st b                                              (not_joinable_of_outer_st)
#   'arity'  a ->* S.as, b ->* S.bs (hnfs found by replayed head steps), |as| != |bs|   (not_joinable_of_outer_arity)
#   'nf'     a, b reduce (replayed LO steps) to distinct normal forms                  (not_joinable_of_outer_nf)
#   'A'      depth 2: a ->* G.as, b ->* G'.bs with st G = st G' = 34 and the j-th outside items differ in state
#                                                                                       (not_joinable_of_outer_st2)
#   'B'      depth 2: a ->* S.as, b ->* S.bs, |as| = |bs|, as[j], bs[j] differ in state (not_joinable_of_outer_hnf_args)
# => not t ~ u. Every hypothesis here is a reduction this module actually performs (head steps on a hash-consed store,
# exact), a state it computes, or a list lookup. A pair is SEPARATED only when such a witness exists; anything else is
# UNDECIDED. There is no budget on the verdict, only on how far we look for a witness.
#
# The census also reuses R31's replayed joins (stage451_join witnesses, re-checked here) and its DESC-GF verdicts
# (class-pair representatives re-checked inside stage451_join.desc_gf_join_dovetail when R31 ran them) from the
# committed data file probes/prototypes/stage469/r31_reuse.json.gz; see build_reuse().
#
# Usage:
#   python3 probes/stage469_kindcensus.py profiles OUT.jsonl.gz [--workers N]   per-term records for the 4,092
#   python3 probes/stage469_kindcensus.py tally PROFILES.jsonl.gz [--r31 DIR]   the table (stdout)
#   python3 probes/stage469_kindcensus.py build-reuse R31_DIR                   (re)write the committed reuse file
import gzip
import json
import os
import sys

import numpy as np

import stage468_hnfaut as HA

HERE = os.path.dirname(os.path.abspath(__file__))
REUSE = os.path.join(HERE, 'prototypes', 'stage469', 'r31_reuse.json.gz')
INF = HA.INF
D = HA.TAB

# default search limits (they bound how hard we LOOK for a witness, never what a witness means)
H_STEPS = 4000      # head steps on the term (stops early once NI positions are certified)
NI = 400            # outside positions examined
HC = 1000           # head steps looking for an hnf of an item whose state is not 34
NF_STEPS, NF_SIZE = 400, 400   # LO normalisation caps for hnf items
NI2, M2, H2 = 48, 24, 2000     # depth 2: first NI2 positions; M2 inner positions; H2 head steps on a state-34 item


# ---- hash-consed terms with their automaton state -------------------------------------------------------------

class Store:
    """id 0 = S; app nodes hash-consed; st[id] = HnfAut.st of the node (computed at creation, exact)."""

    def __init__(self):
        self.F = [None]; self.A = [None]; self.I = {}; self.st = [0]; self.size = [1]

    def app(self, f, a):
        k = (f, a); r = self.I.get(k)
        if r is None:
            r = len(self.F); self.I[k] = r
            self.F.append(f); self.A.append(a)
            self.st.append(D[self.st[f]][self.st[a]])
            self.size.append(min(self.size[f] + self.size[a], 1 << 40))
        return r

    def parse(self, txt):
        return self.of_tree(HA.parse(txt))

    def of_tree(self, t):
        if t == 'S': return 0
        return self.app(self.of_tree(t[0]), self.of_tree(t[1]))

    def tree(self, t):
        if t == 0: return 'S'
        return (self.tree(self.F[t]), self.tree(self.A[t]))

    def show(self, t):
        return HA.show(self.tree(t))

    def spine(self, t):
        """the arguments of t, OUTERMOST first (so the end of the list is the first argument: stack order)"""
        args = []
        while t != 0:
            args.append(self.A[t]); t = self.F[t]
        return args

    def apps(self, h, args):
        """h applied to args (application order: first argument first)"""
        for a in args: h = self.app(h, a)
        return h


def head_step(st, stack):
    """one head step on a spine stack (outermost first); False if it is an hnf (spine length < 3)"""
    if len(stack) < 3: return False
    a = stack.pop(); b = stack.pop(); c = stack.pop()          # S a b c ... -> a c (b c) ...
    stack.append(st.app(b, c)); stack.append(c); stack.extend(st.spine(a))
    return True


def certified(st, stack):
    """the number c of certified outside positions of S.stack: the shortest prefix S a1 .. ak in state 34 leaves
    stack[0:c] (outermost first) outside it; c = 0 if no prefix (not even the whole term) is in state 34."""
    s = 0
    for k in range(len(stack) - 1, -1, -1):
        s = D[s][st.st[stack[k]]]
        if s == INF: return k
    return 0


def run_certify(st, t, steps, want):
    """head-run t up to `steps` steps, stopping once `want` positions are certified (the count never decreases: a
    state-34 prefix is head-divergent, so its outside items are never consumed). Returns (stack, c, steps done)."""
    stack = st.spine(t)
    n = 0
    c = certified(st, stack)
    while n < steps and c < want:
        chunk = min(50, steps - n)
        for _ in range(chunk):
            if not head_step(st, stack): return stack, c, n
            n += 1
        c = certified(st, stack)
    return stack, c, n


def hnf(st, t, cap):
    """(arity, args in application order, steps) if head reduction reaches S with <= 2 arguments within cap steps"""
    stack = st.spine(t)
    for k in range(cap + 1):
        if len(stack) < 3: return len(stack), stack[::-1], k
        if k == cap: return None
        head_step(st, stack)
    return None


def nf(st, t, steps, size):
    """leftmost-outermost normal form id within the caps, or None. The result has no redex (it is a NormalForm)."""
    budget = [steps]

    def go(t):
        if st.size[t] > size: return None
        stack = st.spine(t)
        while len(stack) >= 3:
            if budget[0] <= 0: return None
            budget[0] -= 1
            head_step(st, stack)
            if sum(st.size[x] for x in stack) > size: return None
        r = 0
        for x in reversed(stack):
            y = go(x)
            if y is None: return None
            r = st.app(r, y)
        return r
    return go(t)


# ---- per-term profile ------------------------------------------------------------------------------------------

def profile_of(st, t, lim=None):
    """the exact facts the schema needs about term id t (in store st):
       c      certified outside positions found (>= the length of the lists below is not implied: lists stop at NI)
       steps  head steps used to certify them
       s      item states, outermost first (len = min(c, NI))
       ar     hnf arity of the item, -1 if none found (items in state 34 have none)
       nf     normal-form text of hnf items that LO-normalise within caps, else None
       A      depth 2 (first NI2 positions): for a state-34 item, its own certified inner state word (<= M2), else None
       B      depth 2: for an hnf item, the states of its hnf arguments (application order), else None"""
    L = dict(H=H_STEPS, NI=NI, HC=HC, NFS=NF_STEPS, NFZ=NF_SIZE, NI2=NI2, M2=M2, H2=H2)
    if lim: L.update(lim)
    stack, c, n = run_certify(st, t, L['H'], L['NI'])
    items = stack[:min(c, L['NI'])]
    s, ar, nfs, A, B = [], [], [], [], []
    for P, x in enumerate(items):
        s.append(st.st[x])
        h = None if st.st[x] == INF else hnf(st, x, L['HC'])
        if h is None:
            ar.append(-1); nfs.append(None)
        else:
            ar.append(h[0])
            n_ = nf(st, x, L['NFS'], L['NFZ'])
            nfs.append(st.show(n_) if n_ is not None else None)
        if P < L['NI2']:
            if st.st[x] == INF:
                stk, c2, _ = run_certify(st, x, L['H2'], L['M2'])
                A.append([st.st[y] for y in stk[:min(c2, L['M2'])]])
            else:
                A.append(None)
            B.append([st.st[y] for y in h[1]] if h is not None else None)
    return dict(c=c, steps=n, s=s, ar=ar, nf=nfs, A=A, B=B)


def profile(txt, lim=None):
    st = Store()
    r = profile_of(st, st.parse(txt), lim)
    r['t'] = txt
    return r


# ---- the pair test (scalar reference; the census uses the vectorised twin below) --------------------------------

def separate(p, q):
    """an exact separation witness of two profiles, or None: ('st'|'arity'|'nf', P) or ('A'|'B', P, j); reasons are
    tried in the order of REASONS (each over all positions), as in the vectorised first_reason()"""
    m = min(len(p['s']), len(q['s']))
    for P in range(m):
        if p['s'][P] != q['s'][P]: return ('st', P)
    for P in range(m):
        if p['ar'][P] >= 0 and q['ar'][P] >= 0 and p['ar'][P] != q['ar'][P]: return ('arity', P)
    for P in range(m):
        if p['nf'][P] is not None and q['nf'][P] is not None and p['nf'][P] != q['nf'][P]: return ('nf', P)
    m2 = min(m, len(p['A']), len(q['A']))
    for P in range(m2):
        a, b = p['A'][P], q['A'][P]
        if a is not None and b is not None:
            for j in range(min(len(a), len(b))):
                if a[j] != b[j]: return ('A', P, j)
    for P in range(m2):
        a, b = p['B'][P], q['B'][P]
        if a is not None and b is not None and len(a) == len(b):
            for j in range(len(a)):
                if a[j] != b[j]: return ('B', P, j)
    return None


# ---- deeper witnesses (any depth; HnfSep.not_joinable_of_outer_st34 / not_joinable_hnf_args nest) ----------------

def deep_sep(st, a, b, depth, np_, hs, hc):
    """a nest of the schema separating items a, b (ids), or None: ('st',) | ('arity',) | ('A', P, ...) through two
    state-34 spines (P-th certified outside items) | ('B', j, ...) through two hnfs of one arity (j-th arguments)"""
    if st.st[a] != st.st[b]: return ('st',)
    if depth == 0 or a == b: return None
    if st.st[a] == INF:
        sa, ca, _ = run_certify(st, a, hs, np_)
        sb, cb, _ = run_certify(st, b, hs, np_)
        for P in range(min(ca, cb, np_)):
            r = deep_sep(st, sa[P], sb[P], depth - 1, np_, hs, hc)
            if r: return ('A', P) + r
        return None
    ha = hnf(st, a, hc); hb = hnf(st, b, hc)
    if ha and hb:
        if ha[0] != hb[0]: return ('arity',)
        for j in range(ha[0]):
            r = deep_sep(st, ha[1][j], hb[1][j], depth - 1, np_, hs, hc)
            if r: return ('B', j) + r
    return None


def deep_separate(t_txt, u_txt, max_depth=4, np_=100, hs=3000, hc=1000):
    """iterative deepening over the nest depth for two terms in state 34 (depth 1 = the outside items of t, u)"""
    for depth in range(1, max_depth + 1):
        st = Store()
        r = deep_sep(st, st.parse(t_txt), st.parse(u_txt), depth, np_, hs, hc)
        if r: return r
    return None


# ---- a kernel instance -----------------------------------------------------------------------------------------

def to_lean(st, t):
    return HA.to_lean(st.tree(t))


def lean_list(st, xs):
    return '[' + ', '.join(to_lean(st, x) for x in xs) + ']'


def first_cert(st, t, P, cap=10000):
    """the least number n of head steps after which outside position P of t is certified, and the stack then"""
    stack = st.spine(t)
    for n in range(cap + 1):
        if certified(st, stack) > P: return n, stack
        if not head_step(st, stack): return None
    return None


def lean_instance(name, t_txt, u_txt, P, note=''):
    """Lean text: `theorem name : ¬ Joinable t u` by HnfSep.not_joinable_of_outer_st, every hypothesis by `decide`
    (the reductions as headStepsN n t = some (apps H xs), replayed by the kernel)."""
    st = Store()
    t, u = st.parse(t_txt), st.parse(u_txt)
    parts = []
    for x in (t, u):
        n, stack = first_cert(st, x, P)
        c = certified(st, stack)
        H = st.apps(0, stack[c:][::-1])
        xs = stack[:c][::-1]
        assert st.st[H] == INF and st.apps(H, xs) == st.apps(0, stack[::-1])
        parts.append((n, H, xs, stack[P]))
    (n1, H1, xs1, a), (n2, H2, xs2, b) = parts
    assert st.st[a] != st.st[b]
    return '\n'.join([
        '/-- **Kernel instance**: `%s` and `%s`',
        'are not joinable%s.',
        'Outside item %d is in state %d on the left (after %d head steps) and %d on the right (after %d); both prefixes',
        'are in state 34. -/',
        'theorem %s :',
        '    ¬ Joinable %s',
        '      %s :=',
        '  not_joinable_of_outer_st (H := %s)',
        '    (H\' := %s)',
        '    (xs := %s)',
        '    (ys := %s) (i := %d)',
        '    (a := %s) (b := %s)',
        '    (by decide) (by decide) (headStepsN_sound (n := %d) (by decide)).steps',
        '    (headStepsN_sound (n := %d) (by decide)).steps (by decide) (by decide) (by decide) (by decide) (by decide)',
    ]) % (t_txt, u_txt, (' (' + note + ')') if note else '', P, st.st[a], n1, st.st[b], n2, name, to_lean(st, t),
          to_lean(st, u), to_lean(st, H1), to_lean(st, H2), lean_list(st, xs1), lean_list(st, xs2), P, to_lean(st, a), to_lean(st, b), n1, n2)


# ---- vectorised features --------------------------------------------------------------------------------------
# One row per term; one column per (reason, position[, j]); -1 = no fact. A pair is separated iff some column is
# known on both sides and differs. Column semantics mirror separate() exactly (tested); B columns are keyed by
# (P, arity, j) so that only equal-arity hnfs are compared.

REASONS = ('st', 'arity', 'nf', 'A', 'B')


def features(profiles, ni=NI, ni2=NI2, m2=M2):
    n = len(profiles)
    S = np.full((n, ni), -1, np.int16)
    R = np.full((n, ni), -1, np.int16)
    F = np.full((n, ni), -1, np.int32)
    A = np.full((n, ni2 * m2), -1, np.int16)
    B = np.full((n, ni2 * 3), -1, np.int16)
    nfid = {}
    for i, p in enumerate(profiles):
        k = min(len(p['s']), ni)
        S[i, :k] = p['s'][:k]
        R[i, :k] = p['ar'][:k]
        for P in range(k):
            if p['nf'][P] is not None: F[i, P] = nfid.setdefault(p['nf'][P], len(nfid))
        for P in range(min(k, ni2, len(p['A']))):
            a = p['A'][P]
            if a is not None:
                A[i, P * m2:P * m2 + min(len(a), m2)] = a[:m2]
            b = p['B'][P]
            if b is not None:
                off = {0: None, 1: 0, 2: 1}[len(b)]
                if off is not None:
                    for j, v in enumerate(b): B[i, P * 3 + off + j] = v
    return dict(st=S, arity=R, nf=F, A=A, B=B)


def first_reason(X, i, js):
    """for term i against the terms js: the index into REASONS of the first separating reason, -1 if none"""
    out = np.full(len(js), -1, np.int8)
    left = np.ones(len(js), bool)
    for r, name in enumerate(REASONS):
        M = X[name]
        a = M[i][None, :]; b = M[js]
        hit = ((a >= 0) & (b >= 0) & (a != b)).any(axis=1) & left
        out[hit] = r
        left &= ~hit
    return out


def pair_reasons(X):
    """the reason code (index into REASONS, -1 = not separated) of every pair i < j, in np.triu_indices order"""
    n = X['st'].shape[0]
    parts = [first_reason(X, i, np.arange(i + 1, n)) for i in range(n)]
    return np.concatenate(parts) if parts else np.zeros(0, np.int8)


# ---- the 4,092 and the R31 reuse data ------------------------------------------------------------------------

def universe_r31():
    """the 4,092 terms in R31's order (kw_H4000.jsonl / c_11_forget_D4_H6000.jsonl), from the reuse file"""
    return load_reuse()['terms']


_reuse = None


def load_reuse(path=REUSE):
    global _reuse
    if _reuse is None or path != REUSE:
        with gzip.open(path, 'rt') as f:
            r = json.load(f)
        if path != REUSE: return r
        _reuse = r
    return _reuse


def join_classes(n, joins, terms, check=True):
    """union-find over replayed joins; each witness is re-checked by stage451_join.check (a failure aborts)"""
    par = list(range(n))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    if check:
        import stage451_join as J
    for i, j, w in joins:
        if check:
            assert J.check(terms[i], terms[j], J.Witness.from_json(w)), (i, j)
        par[f(i)] = f(j)
    return np.array([f(x) for x in range(n)])


def build_reuse(r31):
    """the committed reuse file from R31's scratch: terms (R31 order), replayed join witnesses, DESC-GF separated
    class-pair representatives, and a seeded sample of R31's per-pair verdicts (for the agreement test)."""
    terms = [json.loads(l)['t'] for l in open(os.path.join(r31, 'kw_H4000.jsonl'))]
    joins = []
    for l in open(os.path.join(r31, 'join_keq.jsonl')):
        r = json.loads(l)
        if r['joined']: joins.append([r['i'], r['j'], r['wit']])
    dsep = []
    for fn in ('dgf_res.jsonl', 'und_dgf_part1.jsonl', 'und_dgf2.jsonl'):
        for l in open(os.path.join(r31, fn)):
            r = json.loads(l)
            assert r['verdict'] != 'convertible'
            if r['verdict'] == 'separated': dsep.append([r['i'], r['j']])
    v = r31_verdicts(r31, terms, joins, dsep)
    rng = np.random.default_rng(469)
    sample = {}
    I, Jx = np.triu_indices(len(terms), 1)
    for code in ('joined', 'desc', 'kappa', 'undecided'):
        idx = np.nonzero(v == {'joined': 0, 'desc': 1, 'kappa': 2, 'undecided': 3}[code])[0]
        pick = rng.choice(idx, size=min(300, len(idx)), replace=False)
        sample[code] = [[int(I[k]), int(Jx[k])] for k in sorted(pick)]
    return dict(format='stage469-reuse/1', source='probes/prototypes/stage467 (R31 scratch)', terms=terms,
                joins=joins, desc_sep=dsep, r31_sample=sample)


def r31_verdicts(r31, terms, joins, dsep):
    """R31's final partition per pair (np.triu_indices order): 0 joined, 1 DESC-GF, 2 kappa (in-window), 3 undecided
    -- recomputed exactly as R31's tally.py from its scratch arrays"""
    n = len(terms)
    lab = join_classes(n, joins, terms, check=False)
    roots = sorted(set(lab.tolist())); ci = {r: k for k, r in enumerate(roots)}
    lab = np.array([ci[x] for x in lab]); C = len(roots)
    fp = np.load(os.path.join(r31, 'pr_depth2.npy'))
    I, J = np.triu_indices(n, 1); a, b = lab[I], lab[J]
    sepD = np.zeros((C, C), bool); sepK = np.zeros((C, C), bool)
    for i, j in dsep: sepD[lab[i], lab[j]] = sepD[lab[j], lab[i]] = True
    m = fp > 0; sepK[a[m], b[m]] = sepK[b[m], a[m]] = True
    same = a == b
    Dm = sepD[a, b] & ~same
    Km = sepK[a, b] & ~same & ~Dm
    v = np.full(len(a), 3, np.int8)
    v[same] = 0; v[Dm] = 1; v[Km] = 2
    return v


# ---- the census -----------------------------------------------------------------------------------------------

def _prof_worker(txt):
    import resource  # noqa: F401  (keeps the worker import light)
    return profile(txt)


def run_profiles(out, workers=1):
    terms = universe_r31()
    if workers > 1:
        from poolguard import Pool
        with Pool(workers, mem_cap=2 * 2 ** 30, maxtasksperchild=50) as pool:
            recs = pool.map(_prof_worker, terms, chunksize=8)
    else:
        recs = [profile(t) for t in terms]
    with gzip.open(out, 'wt') as f:
        for r in recs: f.write(json.dumps(r, separators=(',', ':')) + '\n')


def load_profiles(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(l) for l in f]


def tally(profiles, reuse, r31_full=None, deep=True):
    """the partition of all pairs, in this precedence: joined [replayed: R31 witnesses re-checked here] / exact
    [replayed + kernel schema: vectorised depth <= 2, then deep nests on the residue, closed under join classes] /
    DESC-GF [R31's re-checked verdicts, only where neither applies] / undecided. Closing a separation under the join
    classes is sound (Joinable is an equivalence: a ~ a', b ~ b', not a ~ b => not a' ~ b')."""
    terms = reuse['terms']; n = len(terms)
    assert [p['t'] for p in profiles] == terms
    lab = join_classes(n, reuse['joins'], terms, check=True)
    roots = sorted(set(lab.tolist())); ci = {r: k for k, r in enumerate(roots)}
    lab = np.array([ci[x] for x in lab]); C = len(roots)
    code = pair_reasons(features(profiles))                    # per pair, exact, before class closure
    I, J = np.triu_indices(n, 1); a, b = lab[I], lab[J]
    same = a == b
    out = dict(pairs=int(len(code)), terms=n, classes=C)
    out['alarm_exact_inside_join_class'] = int(((code >= 0) & same).sum())   # must be 0
    sepE = np.zeros((C, C), bool); m = code >= 0
    sepE[a[m], b[m]] = sepE[b[m], a[m]] = True
    deep_w = []
    if deep:
        res = np.nonzero(~same & ~sepE[a, b])[0]
        seen = set()
        for k in res:
            key = (min(a[k], b[k]), max(a[k], b[k]))
            if key in seen: continue
            seen.add(key)
            w = deep_separate(terms[I[k]], terms[J[k]])
            deep_w.append(dict(i=int(I[k]), j=int(J[k]), w=list(w) if w else None))
            if w: sepE[a[k], b[k]] = sepE[b[k], a[k]] = True
        out['deep_class_pairs_tried'] = len(deep_w)
        out['deep_class_pairs_separated'] = sum(1 for d in deep_w if d['w'])
        out['deep_alarm_same_class'] = 0
    sepD = np.zeros((C, C), bool)
    for i, j in reuse['desc_sep']: sepD[lab[i], lab[j]] = sepD[lab[j], lab[i]] = True
    Em = sepE[a, b] & ~same
    Dm = sepD[a, b] & ~same
    out['joined'] = int(same.sum())
    out['exact'] = int(Em.sum())
    out['exact_direct_by_reason'] = {REASONS[r]: int((code == r).sum()) for r in range(len(REASONS))}
    out['exact_direct'] = int((code >= 0).sum())
    out['exact_by_class_closure_or_deep'] = int(Em.sum() - (code >= 0).sum())
    out['desc_only'] = int((Dm & ~Em).sum())
    out['undecided'] = int((~same & ~Dm & ~Em).sum())
    out['decided_kernel_or_replayed'] = out['joined'] + out['exact']
    out['decided_kernel_or_replayed_fraction'] = out['decided_kernel_or_replayed'] / out['pairs']
    out['decided'] = out['joined'] + out['exact'] + out['desc_only']
    out['decided_fraction'] = out['decided'] / out['pairs']
    out['desc_all'] = int(Dm.sum()); out['desc_and_exact'] = int((Dm & Em).sum())
    from collections import Counter
    prefix_eq = {}
    for L_ in (1, 2, 3, 4, 5, 10, 20, 50, 100, 200, 400):
        cnt = Counter(tuple(p['s'][:L_]) for p in profiles)
        prefix_eq[L_] = int(sum(c * (c - 1) // 2 for c in cnt.values()))
    out['pairs_with_equal_state_prefix'] = prefix_eq
    cs = np.array([p['c'] for p in profiles])
    out['certified_positions'] = dict(min=int(cs.min()), median=int(np.median(cs)), max=int(cs.max()))
    out['items_state34_without_hnf_search'] = int(sum(x == INF for p in profiles for x in p['s']))
    out['items_not34_hnf_found'] = int(sum(1 for p in profiles for x, r in zip(p['s'], p['ar']) if x != INF and r >= 0))
    out['items_not34_no_hnf_found'] = int(sum(1 for p in profiles for x, r in zip(p['s'], p['ar']) if x != INF and r < 0))
    if r31_full is not None:
        v = r31_full
        out['r31'] = {
            'joined': int((v == 0).sum()), 'desc': int((v == 1).sum()), 'kappa': int((v == 2).sum()),
            'undecided': int((v == 3).sum()),
            'kappa_reproduced_exact': int(((v == 2) & Em).sum()),
            'kappa_not_reproduced': int(((v == 2) & ~Em).sum()),
            'desc_reproduced_exact': int(((v == 1) & Em).sum()),
            'undecided_now_exact': int(((v == 3) & Em).sum()),
            'exact_on_r31_joined': int(((v == 0) & Em).sum()),
            'joined_agree': bool(((v == 0) == same).all()),
        }
    out['_codes'] = code; out['_E'] = Em; out['_D'] = Dm; out['_same'] = same; out['_deep'] = deep_w
    return out


def render(t):
    P = t['pairs']
    pc = lambda x: '%.4f %%' % (100.0 * x / P)
    L = ['# Stage 469: the <= 11-leaf head-divergent census with certified kinds (probes/stage469_kindcensus.py)',
         '# %d terms (R31 universe, all in BEKW state 34 = NoHnf [kernel, HnfAut.U4092_noHnf]), %d pairs.' % (t['terms'], P),
         '# Precedence: joined > exact > DESC-GF > undecided. "exact" = the HnfSep schema (Universality/HnfSep.lean):',
         '# replayed head steps to spines whose prefixes are in state 34, then a computed state (or arity / nf / nested)',
         '# difference at one outside position; closed under the replayed join classes.',
         '',
         '| category | pairs | share | label |',
         '|---|---|---|---|',
         '| joined | %d | %s | [replayed] R31 stage451_join witnesses, re-checked |' % (t['joined'], pc(t['joined'])),
         '| exact state-separated | %d | %s | [replayed + kernel schema] |' % (t['exact'], pc(t['exact'])),
         '| DESC-GF only | %d | %s | [checked] R31 verdicts (not re-run here) |' % (t['desc_only'], pc(t['desc_only'])),
         '| undecided | %d | %s | |' % (t['undecided'], pc(t['undecided'])),
         '',
         'decided resting only on replayed reductions + kernel lemmas: %d = %s' % (
             t['decided_kernel_or_replayed'], pc(t['decided_kernel_or_replayed'])),
         'decided overall: %d = %s' % (t['decided'], pc(t['decided'])),
         '',
         'exact, direct (per pair, before class closure) by first reason: %s (total %d)' % (
             json.dumps(t['exact_direct_by_reason']), t['exact_direct']),
         'exact, added by deep nests (<= 4 levels) on residual class pairs + class closure: %d (class pairs tried %d, separated %d)' % (
             t['exact_by_class_closure_or_deep'], t.get('deep_class_pairs_tried', 0), t.get('deep_class_pairs_separated', 0)),
         'DESC-GF-separated pairs (R31) also exact: %d of %d' % (t['desc_and_exact'], t['desc_all']),
         'soundness alarm (direct exact separation inside a join class): %d' % t['alarm_exact_inside_join_class'],
         'certified outside positions per term (stop at %d): %s' % (NI, json.dumps(t['certified_positions'])),
         'pairs whose outside state words agree on the first L positions (L: pairs): %s' % json.dumps(
             t['pairs_with_equal_state_prefix']),
         'items examined: state 34 (no hnf, kernel) %d; state != 34 with hnf found %d; state != 34, no hnf within %d steps %d' % (
             t['items_state34_without_hnf_search'], t['items_not34_hnf_found'], HC, t['items_not34_no_hnf_found']),
         ]
    if 'r31' in t:
        r = t['r31']
        L += ['',
              'against R31 (notes §60; its scratch partition recomputed exactly: joined %d, DESC-GF %d, kappa %d, undecided %d):' % (
                  r['joined'], r['desc'], r['kappa'], r['undecided']),
              '  R31 kappa (in-window) separations reproduced exactly: %d; NOT reproduced: %d' % (
                  r['kappa_reproduced_exact'], r['kappa_not_reproduced']),
              '  R31 DESC-GF separations also exact: %d' % r['desc_reproduced_exact'],
              '  R31 undecided now exact: %d' % r['undecided_now_exact'],
              '  exact separations on R31-joined pairs (must be 0): %d; join classes identical: %s' % (
                  r['exact_on_r31_joined'], r['joined_agree']),
              ]
    if t['_deep']:
        L += ['', 'deep witnesses on residual class pairs (i j: nest; A = through state-34 spines, B = through hnfs):']
        L += ['  %d %d: %s' % (d['i'], d['j'], ' '.join(map(str, d['w'])) if d['w'] else 'none') for d in t['_deep']]
    return '\n'.join(L) + '\n'


def main(argv):
    cmd = argv[1]
    if cmd == 'profiles':
        w = int(argv[argv.index('--workers') + 1]) if '--workers' in argv else 1
        run_profiles(argv[2], w)
    elif cmd == 'build-reuse':
        r = build_reuse(argv[2])
        os.makedirs(os.path.dirname(REUSE), exist_ok=True)
        with gzip.open(REUSE, 'wt') as f:
            json.dump(r, f, separators=(',', ':'))
    elif cmd == 'tally':
        profs = load_profiles(argv[2])
        reuse = load_reuse()
        v = None
        if '--r31' in argv:
            d = argv[argv.index('--r31') + 1]
            v = r31_verdicts(d, reuse['terms'], reuse['joins'], reuse['desc_sep'])
        sys.stdout.write(render(tally(profs, reuse, v)))
    else:
        raise SystemExit('unknown command ' + cmd)


if __name__ == '__main__':
    main(sys.argv)
