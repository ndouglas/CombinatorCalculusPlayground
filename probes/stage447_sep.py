# Stage 447: the regular separator probe for CL(S) (C33 / C33').
#
# Promotes the L14 / M15 scratch tools (probes/prototypes/stage447/l14/{gsep,sep,drive}.py,
# probes/prototypes/stage447/m15/{hsep,lib}.py) to one committed, tested probe:
#
# * `separate(t, u, budget)`: tree-automata completion with a bounded budget. First the Genet-style position-naming
#   completions G0..G4 (L14 gsep.py: initial states = the exact subterms of t, u; an unsatisfied S-configuration
#   S qx qy qz -> q gets fresh states name(q, L) for x z and name(q, R) for y z, named by the initial base state and a
#   path suffix of length <= h), then the value-abstraction ladder K1..K3Wall (L14 sep.py: a state is (exact tag,
#   depth-K truncation, watched-normal-form flags)). A result is a `Cert` in the format of TreeAut.lean (`Aut`:
#   leaf state sv, transitions (a, b, r), an explicit closed `reach` list, accepted states q1, q2).
# * `ladder(t, u, k, budget)`: the C33' ladder. (1) the pair itself; (2) leftmost-outermost reducts, kk steps on each
#   side for kk in budget.ks (kk <= k); (3) head-normal-form lifting (M15 §4.2 / hsep.py): head-normalise both sides,
#   different hnf arity -> a 'shape' automaton; equal arity -> descend (depth first) into differing components, trying
#   the base separator at each node, and lift a component separation through the hnf layers by adding a universal state
#   and fresh hnf states. Every certificate RECORDS the reduction sequences used (`steps_t`, `steps_u`: redex positions,
#   paths over L = function side / R = argument side), so a separation "after k steps" is a certificate for named
#   reducts t ->* t', u ->* u' with t', u' not joinable; by confluence t, u are then not joinable, hence not convertible.
# * `check(cert, t, u)`: the INDEPENDENT checker. It shares no code with the completion (own redex replay, own runs, own
#   loops): it replays the recorded steps, then checks exactly the conditions of TreeAut.lean -- `closedS` (every chain
#   (sv, qx, p2), (p2, qy, p1), (p1, qz, q) has a ∈ δ(qx, qz), b ∈ δ(qy, qz) with (a, b, q) a transition), `reachClosed`
#   ((sv, sv) ∈ reach; reach closed under paired transitions), `Acc` via runs (q1 ∈ runs t', q2 ∈ runs u') and
#   (q1, q2) ∉ reach.
# * CLI:  census SET START COUNT OUT   (SET: a name in SETS or a path; appends JSONL records to OUT)
#         gen-fjb OUT                  (writes the F(j, b) input list)
#         summary JSONL...             (the census tables, printed)
#
# * Stage 454 (docs/superpowers/specs/2026-12-06-fast-completion-design.md, Goal 1): semantics-preserving speedups.
#   `_Completion.run` reads the leaf-predecessor index SR[p] = {qx : (sv, qx) -> p} instead of scanning R[p] for
#   p3 == sv (the configurations, and their order, are those of `run_ref`); `common_pairs` is a bitset closure
#   (= `common_pairs_ref`), `common_pairs_until` stops early once a target pair enters it; `check` indexes closedS and
#   reachClosed (= `check_ref`). The pre-454 code is kept verbatim as `run_ref`, `common_pairs_ref`,
#   `check_ref`; probes/test_stage454_fast.py asserts equality (automaton, reach, verdicts on accepted and tampered
#   certificates).
#
# Memory: single process; every completion is capped (states, transitions, S-configurations, wall time); terms in the
# ladder are capped in size. Run census chunks under memguard.sh 3000 timeout 900.
import json
import os
import sys
import time
from typing import NamedTuple

sys.setrecursionlimit(100000)

HERE = os.path.dirname(os.path.abspath(__file__))
PROTO = os.path.join(HERE, 'prototypes', 'stage447')
SETS = {
    'cand': 'l14/cand.txt', 'refuted': 'l14/refuted.txt', 'saw': 'l14/saw.txt', 'sawbig': 'l14/sawbig.txt',
    'twins': 'l14/twins.txt', 'ctrl': 'l14/ctrl.txt', 'joinedctrl': 'l14/joinedctrl.txt', 'fjb': 'fjb.txt',
}

# --- terms: 'S' or pairs (f, a) ----------------------------------------------------------------------------------------
S = 'S'


def app(*xs):
    t = xs[0]
    for x in xs[1:]:
        t = (t, x)
    return t


def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0

    def seq():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ')':
            tk = toks[pos]
            pos += 1
            if tk == '(':
                x = seq()
                if pos >= len(toks) or toks[pos] != ')':
                    raise ValueError('unbalanced: ' + s)
                pos += 1
            elif tk == 'S':
                x = S
            else:
                raise ValueError('unknown token %r' % tk)
            t = x if t is None else (t, x)
        return t
    t = seq()
    if t is None or pos != len(toks):
        raise ValueError('bad term: ' + s)
    return t


def show(t):
    if t == S:
        return 'S'
    f, a = t
    sa = show(a)
    return show(f) + ' ' + (sa if a == S else '(' + sa + ')')


def size(t, memo=None):
    memo = {} if memo is None else memo
    if t == S:
        return 1
    k = id(t)
    r = memo.get(k)
    if r is None:
        r = memo[k] = size(t[0], memo) + size(t[1], memo)
    return r


def is_redex(t):
    return t != S and t[0] != S and t[0][0] != S and t[0][0][0] == S


def contract(t):
    x, y, z = t[0][0][1], t[0][1], t[1]
    return ((x, z), (y, z))


def is_nf(t):
    if t == S:
        return True
    return not is_redex(t) and is_nf(t[0]) and is_nf(t[1])


def subterms(t, acc):
    st = [t]
    while st:
        v = st.pop()
        if v in acc:
            continue
        acc.add(v)
        if v != S:
            st.append(v[0])
            st.append(v[1])
    return acc


def spine(t):
    args = []
    while t != S:
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def step_at(t, path):
    """contract the redex at `path` (string over L/R); ValueError if there is none"""
    nodes = []
    v = t
    for c in path:
        if v == S:
            raise ValueError('bad path')
        nodes.append(v)
        v = v[0] if c == 'L' else v[1]
    if not is_redex(v):
        raise ValueError('no redex at ' + path)
    v = contract(v)
    for node, c in zip(reversed(nodes), reversed(path)):
        v = (v, node[1]) if c == 'L' else (node[0], v)
    return v


def replay(t, steps):
    for p in steps:
        t = step_at(t, p)
    return t


def lo_path(t):
    """position of the leftmost-outermost redex, or None"""
    stack = [(t, '')]
    while stack:
        v, p = stack.pop()
        if v == S:
            continue
        if is_redex(v):
            return p
        stack.append((v[1], p + 'R'))
        stack.append((v[0], p + 'L'))
    return None


def lo_reduce(t, k, maxsize):
    steps = []
    for _ in range(k):
        p = lo_path(t)
        if p is None:
            break
        u = step_at(t, p)
        if size(u) > maxsize:
            break
        t = u
        steps.append(p)
    return t, steps


def head_normalise(t, cap, maxsize):
    """head steps until the S-spine has < 3 arguments: (hnf, steps) or (None, steps) past the caps"""
    steps = []
    for _ in range(cap):
        h, args = spine(t)
        if len(args) < 3:
            return t, steps
        if size(t) > maxsize:
            return None, steps
        p = 'L' * (len(args) - 3)
        t = step_at(t, p)
        steps.append(p)
    return None, steps


def reducts(t):
    out = []
    if t == S:
        return out
    if is_redex(t):
        out.append(contract(t))
    f, a = t
    out.extend((f2, a) for f2 in reducts(f))
    out.extend((f, a2) for a2 in reducts(a))
    return out


def joinsearch(t1, t2, maxsize=60, maxn=400):
    """bounded two-sided BFS (L14 drive.py): True if a common reduct is found, None if not within budget"""
    if t1 == t2:
        return True
    seen = [{t1}, {t2}]
    fr = [[t1], [t2]]
    while fr[0] or fr[1]:
        for s in (0, 1):
            nxt = []
            for v in fr[s]:
                for w in reducts(v):
                    if w in seen[s] or size(w) > maxsize:
                        continue
                    if w in seen[1 - s]:
                        return True
                    seen[s].add(w)
                    nxt.append(w)
                    if len(seen[s]) > maxn:
                        return None
            fr[s] = nxt
    return None


# --- the F(j, b) family (M15 §4.2) ------------------------------------------------------------------------------------
C_NUM = ((S, (S, S)), (S, S))      # c = S (S S) (S S)


def tower(n, x):
    for _ in range(n):
        x = app(S, S, x)
    return x


def fjb(j, b, y=S):
    """F(j, b) = T_j c (T_{b+1} c) y with T_n x = (S S)^n x"""
    return app(tower(j, C_NUM), tower(b + 1, C_NUM), y)


# --- certificates and budgets -----------------------------------------------------------------------------------------
class Cert(NamedTuple):
    sv: int
    trans: tuple          # (a, b, r): app of an a-term and a b-term may be in r
    reach: tuple          # closed set of state pairs containing (sv, sv)
    q1: int
    q2: int
    steps_t: tuple = ()   # redex positions: t ->* t' along these
    steps_u: tuple = ()
    level: str = ''
    nstates: int = 0


class Budget(NamedTuple):
    g_levels: tuple = (0, 1, 2, 3, 4)
    v_levels: tuple = ('K1', 'K2', 'K1W', 'K2W', 'K3', 'K3W', 'K4W', 'K2Wall', 'K3Wall')
    g_maxst: int = 4000
    v_maxst: int = 3000
    maxtr: int = 40000
    maxcf: int = 1_000_000
    tmax: float = 5.0          # wall time per completion level
    ks: tuple = (4, 8, 16)     # leftmost-outermost reduct depths (each <= k)
    lo_maxsize: int = 400
    hnf_cap: int = 3000        # head steps per head normalisation
    hnf_maxsize: int = 5000
    hnf_depth: int = 12
    hnf_nodes: int = 40
    hnf_time: float = 120.0
    hnf_g_levels: tuple = (0, 1)
    hnf_v_levels: tuple = ('K2W', 'K2Wall', 'K3Wall')
    hnf_tmax: float = 3.0


class Cap(Exception):
    pass


class AntichainCap(Cap):
    """the antichain closure recorded more than its term cap: no answer (never a partial reach)"""


ANTICHAIN_MAXTERMS = 1_000_000        # default cap on terms recorded by _Completion.antichain_closure (read per call)


# --- completion (the separator side) ----------------------------------------------------------------------------------
class _Completion:
    """worklist completion engine: transitions D[(a, b)] = {r}; every S-configuration is examined when its last
    transition appears; `fix` is supplied by the abstraction"""

    def __init__(self, maxst, maxtr, maxcf, tmax):
        self.D, self.R, self.F = {}, {}, {}
        self.I, self.V = {}, []
        self.work = []
        self.ntr = self.ncf = 0
        self.lim = (maxst, maxtr, maxcf, tmax)
        self._sv = None           # the leaf state of the current `run` (None before it)
        self.SR = {}              # SR[p] = {qx : (sv, qx) -> p}, kept by `add` once `run` has set _sv.
        # SR stays correct ONLY if D is changed exclusively through `add()` (a direct write to D / R would desync it).

    def sid(self, v):
        i = self.I.get(v)
        if i is None:
            i = self.I[v] = len(self.V)
            self.V.append(v)
        return i

    def add(self, p, q, r):
        s = self.D.setdefault((p, q), set())
        if r in s:
            return
        s.add(r)
        self.R.setdefault(r, set()).add((p, q))
        self.F.setdefault(p, set()).add((q, r))
        if p == self._sv:
            self.SR.setdefault(r, set()).add(q)
        self.ntr += 1
        self.work.append((p, q, r))

    def satisfied(self, qx, qy, qz, q):
        D = self.D
        for a in D.get((qx, qz), ()):
            for b in D.get((qy, qz), ()):
                if q in D.get((a, b), ()):
                    return True
        return False

    def _index_sv(self, sv):
        """(re)build SR for leaf state sv from the transitions present; `add` keeps it current from here on"""
        self._sv = sv
        self.SR = {}
        for (p, q), rs in self.D.items():
            if p == sv:
                for r in rs:
                    self.SR.setdefault(r, set()).add(q)

    def _sv_preds(self, p):
        """the qx with (sv, qx) -> p, in the iteration order of R[p] (the order `run_ref` finds them in): read off SR
        when there is at most one, else by the scan of R[p] that `run_ref` does"""
        s = self.SR.get(p)
        if not s:
            return ()
        if len(s) == 1:
            return tuple(s)
        sv = self._sv
        return [qx for (p3, qx) in self.R[p] if p3 == sv]

    def run(self, sv, fix):
        """`run_ref` with the leaf-predecessor index: the same configurations, examined in the same order, so the
        same fix calls and the same automaton (state numbering included)"""
        maxst, maxtr, maxcf, tmax = self.lim
        t0 = time.time()
        it = 0
        F, R, SR = self.F, self.R, self.SR
        if self._sv != sv:
            self._index_sv(sv)
            SR = self.SR
        while self.work:
            a, b, r = self.work.pop()
            it += 1
            if (it & 255) == 0:
                if len(self.V) > maxst or self.ntr > maxtr or self.ncf > maxcf:
                    raise Cap('states %d trans %d configs %d' % (len(self.V), self.ntr, self.ncf))
                if time.time() - t0 > tmax:
                    raise Cap('time')
            cfs = []
            if a == sv:                                   # (sv, qx) -> p2 is the bottom transition
                for (qy, p1) in list(F.get(r, ())):
                    for (qz, q) in list(F.get(p1, ())):
                        cfs.append((b, qy, qz, q))
            if a in SR:                                   # (p2, qy) -> p1 is the middle transition
                fr = list(F.get(r, ()))
                for qx in self._sv_preds(a):
                    for (qz, q) in fr:
                        cfs.append((qx, b, qz, q))
            for (p2, qy) in list(R.get(a, ())):           # (p1, qz) -> q is the top transition
                if p2 in SR:
                    for qx in self._sv_preds(p2):
                        cfs.append((qx, qy, b, r))
            for c in cfs:
                self.ncf += 1
                if not self.satisfied(*c):
                    fix(*c)

    def run_ref(self, sv, fix):
        """the pre-Stage-454 run (reference for the differential tests)"""
        maxst, maxtr, maxcf, tmax = self.lim
        t0 = time.time()
        it = 0
        F, R = self.F, self.R
        while self.work:
            a, b, r = self.work.pop()
            it += 1
            if (it & 255) == 0:
                if len(self.V) > maxst or self.ntr > maxtr or self.ncf > maxcf:
                    raise Cap('states %d trans %d configs %d' % (len(self.V), self.ntr, self.ncf))
                if time.time() - t0 > tmax:
                    raise Cap('time')
            cfs = []
            if a == sv:                                   # (sv, qx) -> p2 is the bottom transition
                for (qy, p1) in list(F.get(r, ())):
                    for (qz, q) in list(F.get(p1, ())):
                        cfs.append((b, qy, qz, q))
            for (p3, qx) in list(R.get(a, ())):           # (p2, qy) -> p1 is the middle transition
                if p3 == sv:
                    for (qz, q) in list(F.get(r, ())):
                        cfs.append((qx, b, qz, q))
            for (p2, qy) in list(R.get(a, ())):           # (p1, qz) -> q is the top transition
                for (p3, qx) in list(R.get(p2, ())):
                    if p3 == sv:
                        cfs.append((qx, qy, b, r))
            for c in cfs:
                self.ncf += 1
                if not self.satisfied(*c):
                    fix(*c)

    def common_pairs(self, sv):
        """the least set of state pairs containing (sv, sv) and closed under paired transitions"""
        return self.common_pairs_until(sv)[0]

    def common_pairs_until(self, sv, target=None):
        """(reach, hit). target None: (common_pairs(sv), False). Otherwise the closure stops as soon as `target`
        enters it: hit True (reach is then a PARTIAL closure containing target, not a certificate's reach), or hit
        False and reach is the full closure. Rows of the relation are Python-int bitsets over state numbers."""
        by1, by2 = {}, {}                                 # by1[a][b] = by2[b][a] = targets of (a, b)
        for (a, b), rs in self.D.items():
            if a < 0 or b < 0 or any(r < 0 for r in rs):
                raise ValueError('common_pairs: negative state in transition (%r, %r) -> %r' % (a, b, rs))
            by1.setdefault(a, {})[b] = tuple(rs)
            by2.setdefault(b, {})[a] = tuple(rs)
        dom1, dom2 = {}, {}                               # dom1[a] = bitset of b with (a, b) a transition pair
        for by, dom in ((by1, dom1), (by2, dom2)):
            for x, f in by.items():
                m = 0
                for y in f:
                    m |= 1 << y
                dom[x] = m
        row = {sv: 1 << sv}                               # row[c] = bitset of c2 with (c, c2) in reach
        if target == (sv, sv):
            return {(sv, sv)}, True
        work = [(sv, sv)]
        while work:
            x, x2 = work.pop()
            for by, dom in ((by1, dom1), (by2, dom2)):    # (x, x2) as the left, then as the right children
                f1, d2 = by.get(x), dom.get(x2)
                if not f1 or not d2:
                    continue
                f2 = by[x2]
                for y, rs in f1.items():                  # partner pairs (y, y2) in reach with (x2, y2) / (y2, x2)
                    cand = row.get(y, 0) & d2
                    while cand:
                        low = cand & -cand
                        cand ^= low
                        rs2 = f2[low.bit_length() - 1]
                        for c in rs:
                            rc = new = row.get(c, 0)
                            for c2 in rs2:
                                m = 1 << c2
                                if not new & m:
                                    new |= m
                                    work.append((c, c2))
                                    if target is not None and (c, c2) == target:
                                        row[c] = new
                                        return _bit_pairs(row), True
                            if new != rc:
                                row[c] = new
        return _bit_pairs(row), False

    def common_pairs_ref(self, sv):
        """the pre-Stage-454 common_pairs (reference for the differential tests)"""
        by1, by2 = {}, {}
        for (a, b), rs in self.D.items():
            by1.setdefault(a, []).append((b, rs))
            by2.setdefault(b, []).append((a, rs))
        reach = {(sv, sv)}
        work = [(sv, sv)]

        def push(rs, rs2):
            for c in rs:
                for c2 in rs2:
                    if (c, c2) not in reach:
                        reach.add((c, c2))
                        work.append((c, c2))
        while work:
            x, x2 = work.pop()
            for (b, rs) in by1.get(x, ()):                # (x, x2) as the left children
                for (b2, rs2) in by1.get(x2, ()):
                    if (b, b2) in reach:
                        push(rs, rs2)
            for (a, rs) in by2.get(x, ()):                # (x, x2) as the right children
                for (a2, rs2) in by2.get(x2, ()):
                    if (a, a2) in reach:
                        push(rs, rs2)
        return reach

    def antichain_closure(self, sv, target=None, cap=None):
        """Stage 458: the reach closure by antichain subset exploration (docs/rta97-r25-recon-2026-12-07.md section 1).
        reach = U_t runs(t) x runs(t) over all terms t, and runs(t1 t2) = runs(t1) . runs(t2) is a monotone product, so
        reach = U_X X x X over the MAXIMAL reachable run-sets X. Worklist: every queued X is multiplied (both orders)
        with every current member; a product contained in a member is dropped, members it contains are removed.
        Returns (masks, terms, hit): masks = {X (int bitset over states): term index} (the final antichain when hit is
        None), terms[i] = 'S' or (left index, right index) with runs(term i) = its mask, hit = the index of a term whose
        runs contain both target states (None if target is None or not in reach). Raises AntichainCap once more than
        `cap` terms (default ANTICHAIN_MAXTERMS) are recorded. NOTE: on a hit (early exit) `masks` is only a PARTIAL
        antichain and must not be used as reach; build reach (antichain_reach) only when hit is None."""
        cap = ANTICHAIN_MAXTERMS if cap is None else cap
        by1 = {}                                          # by1[a] = [(b, bitset of targets of (a, b))]
        for (a, b), rs in self.D.items():
            if a < 0 or b < 0 or any(r < 0 for r in rs):
                raise ValueError('antichain_closure: negative state in transition (%r, %r) -> %r' % (a, b, rs))
            m = 0
            for r in rs:
                m |= 1 << r
            by1.setdefault(a, []).append((b, m))
        dom = {a: sum(1 << b for b, _ in f) for a, f in by1.items()}

        def mul(X, Y):                                    # runs of an application, from the runs of its parts
            acc = 0
            while X:
                low = X & -X
                X ^= low
                a = low.bit_length() - 1
                d = dom.get(a)
                if d is None or not d & Y:
                    continue
                for b, m in by1[a]:
                    if (Y >> b) & 1:
                        acc |= m
            return acc

        tm = None if target is None else (1 << target[0]) | (1 << target[1])
        terms = ['S']
        A = {}                                            # the current antichain: mask -> term index
        queue = []

        def offer(X, ti):
            for Y in A:
                if X & ~Y == 0:
                    return False
            for Y in [Y for Y in A if Y & ~X == 0]:
                del A[Y]
            A[X] = ti
            queue.append(X)
            return True
        L = 1 << sv
        offer(L, 0)
        if tm is not None and L & tm == tm:
            return A, terms, 0
        qi = 0
        while qi < len(queue):
            X = queue[qi]
            qi += 1
            xi = A.get(X)
            if xi is None:                                # superseded before it was processed
                continue
            for Y in list(A):
                yi = A.get(Y)
                if yi is None:
                    continue
                for (L1, l1, R1, r1) in (((X, xi, Y, yi), (Y, yi, X, xi)) if Y != X else ((X, xi, X, xi),)):
                    Z = mul(L1, R1)
                    if Z == 0:
                        continue
                    terms.append((l1, r1))
                    zi = len(terms) - 1
                    if tm is not None and Z & tm == tm:
                        return A, terms, zi
                    if not offer(Z, zi):
                        terms.pop()
                    elif len(terms) > cap:
                        raise AntichainCap('antichain closure: more than %d terms recorded (antichain %d, queue %d '
                                           'of %d)' % (cap, len(A), qi, len(queue)))
                    if X not in A:
                        break
                if X not in A:                            # X was superseded: its superset is queued
                    break
        return A, terms, None

    def common_pairs_antichain(self, sv, cap=None):
        """= common_pairs_ref(sv), computed by antichain_closure (raises AntichainCap past the cap)"""
        masks, _, _ = self.antichain_closure(sv, None, cap)
        return antichain_reach(masks)

    def common_pairs_antichain_until(self, sv, target, cap=None):
        """(hit, witness): hit True iff target is in common_pairs_ref(sv); then witness is a term (S-tuple form) whose
        runs contain both target states, else None"""
        _, terms, hit = self.antichain_closure(sv, target, cap)
        if hit is None:
            return False, None
        return True, antichain_term(terms, hit)

    def cert(self, sv, q1, q2, level):
        trans = tuple(sorted((a, b, r) for (a, b), rs in self.D.items() for r in rs))
        reach = tuple(sorted(self.common_pairs(sv)))
        return Cert(sv, trans, reach, q1, q2, (), (), level, len(self.V))


def antichain_reach(masks):
    """U_X X x X over the masks of an antichain (Stage 458)"""
    out = set()
    for X in masks:
        bs = []
        while X:
            low = X & -X
            X ^= low
            bs.append(low.bit_length() - 1)
        for a in bs:
            for b in bs:
                out.add((a, b))
    return out


def antichain_term(terms, i):
    """the term recorded as terms[i] by _Completion.antichain_closure, built bottom-up (shared subterms, no
    recursion); children always have smaller indices"""
    need, stack = set(), [i]
    while stack:
        j = stack.pop()
        if j in need:
            continue
        need.add(j)
        if terms[j] != 'S':
            stack.extend(terms[j])
    built = {}
    for j in sorted(need):
        x = terms[j]
        built[j] = S if x == 'S' else (built[x[0]], built[x[1]])
    return built[i]


def _bit_pairs(row):
    """{(c, c2)} from bitset rows row[c]"""
    out = set()
    for c, r in row.items():
        while r:
            low = r & -r
            out.add((c, low.bit_length() - 1))
            r ^= low
    return out


def _g_complete(t1, t2, h, bud):
    C = _Completion(bud.g_maxst, bud.maxtr, bud.maxcf, bud.tmax)
    sv = C.sid(('i', S))
    val_memo = {}

    def val(t):
        if t == S:
            return sv
        r = val_memo.get(t)
        if r is None:
            p, q = val(t[0]), val(t[1])
            r = val_memo[t] = C.sid(('i', t))
            C.add(p, q, r)
        return r
    q1, q2 = val(t1), val(t2)

    def name(q, s):
        v = C.V[q]
        if v[0] == 'i':
            return C.sid(('n', q, s))
        return C.sid(('n', v[1], (v[2] + s)[-h:] if h > 0 else ''))

    def fix(qx, qy, qz, q):
        n1, n2 = name(q, 'L'), name(q, 'R')
        C.add(qx, qz, n1)
        C.add(qy, qz, n2)
        C.add(n1, n2, q)
    C.run(sv, fix)
    return C, sv, q1, q2


class _Abs:
    """L14 value abstraction: (exact tag if in E, depth-K truncation with watched atoms, unapplied-watched flags)"""

    def __init__(self, K, E, W):
        self.K, self.E, self.W = K, E, list(W)
        self.Wi = {w: i for i, w in enumerate(self.W)}

    def cut(self, tr, k):
        if k == 0:
            return '*'
        if isinstance(tr, str):
            return tr
        return (self.cut(tr[0], k - 1), self.cut(tr[1], k - 1))

    def leaf(self):
        tag = S if S in self.E else None
        i = self.Wi.get(S)
        return (tag, 'W%d' % i if i is not None else S, (1 << i) if i is not None else 0)

    def app(self, p, q):
        tp, trp, fp = p
        tq, trq, fq = q
        tag = None
        if tp is not None and tq is not None:
            c = (tp, tq)
            if c in self.E:
                tag = c
        i = self.Wi.get(tag) if tag is not None else None
        tr = ('W%d' % i) if i is not None else self.cut((trp, trq), self.K)
        bp = (1 << self.Wi[tp]) if (tp is not None and tp in self.Wi) else 0
        f = fq | (fp & ~bp) | ((1 << i) if i is not None else 0)
        return (tag, tr, f)


def _v_complete(t1, t2, ab, bud):
    C = _Completion(bud.v_maxst, bud.maxtr, bud.maxcf, bud.tmax)

    def nat(p, q):
        return C.sid(ab.app(C.V[p], C.V[q]))
    sv = C.sid(ab.leaf())
    val_memo = {}

    def val(t):
        if t == S:
            return sv
        r = val_memo.get(t)
        if r is None:
            p, q = val(t[0]), val(t[1])
            r = val_memo[t] = nat(p, q)
            C.add(p, q, r)
        return r
    q1, q2 = val(t1), val(t2)

    def fix(qx, qy, qz, q):
        if not C.D.get((qx, qz)):
            C.add(qx, qz, nat(qx, qz))
        if not C.D.get((qy, qz)):
            C.add(qy, qz, nat(qy, qz))
        C.add(min(C.D[(qx, qz)]), min(C.D[(qy, qz)]), q)
    C.run(sv, fix)
    return C, sv, q1, q2


def _ordered_nfs(ts):
    return sorted((v for v in ts if v != S and is_nf(v)), key=lambda v: (-size(v), show(v)))


def _v_specs(t1, t2):
    s1, s2 = subterms(t1, set()), subterms(t2, set())
    E = s1 | s2
    Wd = _ordered_nfs(s1 ^ s2)[:6]
    Wall = _ordered_nfs(E)[:8]
    return E, {'K1': (1, []), 'K2': (2, []), 'K1W': (1, Wd), 'K2W': (2, Wd), 'K3': (3, []), 'K3W': (3, Wd),
               'K4W': (4, Wd), 'K2Wall': (2, Wall), 'K3Wall': (3, Wall)}


def separate(t, u, budget=None, g_levels=None, v_levels=None, log=None):
    """direct separation of (t, u): G levels then value levels; a checked Cert or None"""
    bud = budget or Budget()
    g_levels = bud.g_levels if g_levels is None else g_levels
    v_levels = bud.v_levels if v_levels is None else v_levels
    if t == u:
        return None
    attempts = [('G%d' % h, h) for h in g_levels]
    if v_levels:
        E, specs = _v_specs(t, u)
        attempts += [(name, specs[name]) for name in v_levels]
    for name, arg in attempts:
        try:
            if name[0] == 'G':
                C, sv, q1, q2 = _g_complete(t, u, arg, bud)
            else:
                K, W = arg
                if name.endswith('W') or name.endswith('Wall'):
                    if not W:
                        continue
                C, sv, q1, q2 = _v_complete(t, u, _Abs(K, E, W), bud)
        except Cap as e:
            if log is not None:
                log.append((name, 'cap: ' + str(e)))
            continue
        if q1 == q2:
            if log is not None:
                log.append((name, 'same-state'))
            continue
        cert = C.cert(sv, q1, q2, name)
        if (q1, q2) in set(cert.reach):
            if log is not None:
                log.append((name, 'merged', cert.nstates))
            continue
        if not check(cert, t, u):
            raise AssertionError('completion produced a certificate the checker rejects at ' + name)
        if log is not None:
            log.append((name, 'SEP', cert.nstates, len(cert.trans)))
        return cert
    return None


# --- hnf lifting ------------------------------------------------------------------------------------------------------
def _fresh(cert):
    return cert.nstates


def _with_universal(trans, sv, n):
    """add a state U with (x, y) -> U for x, y in {sv, U}: every application term is in U"""
    U = n
    return trans + [(sv, sv, U), (sv, U, U), (U, sv, U), (U, U, U)], U, n + 1


def shape_cert(k1, k2, steps_t, steps_u):
    """hnfs S a_1..a_k1 and S b_1..b_k2 (k1 != k2 <= 2): states sv (S), H1 (S x), H2 (S x y)"""
    sv = 0
    trans, U, n = _with_universal([], sv, 1)
    H1, H2 = n, n + 1
    trans += [(sv, sv, H1), (sv, U, H1), (H1, sv, H2), (H1, U, H2)]
    C = _Completion(10**9, 10**9, 10**9, 1e9)
    for (a, b, r) in trans:
        C.add(a, b, r)
    hs = (sv, H1, H2)
    return Cert(sv, tuple(sorted(trans)), tuple(sorted(C.common_pairs(sv))), hs[k1], hs[k2],
                tuple(steps_t), tuple(steps_u), 'shape', H2 + 1)


def lift(cert, arity, comp, steps_t, steps_u):
    """a separation of component `comp` of two hnfs S a_1..a_arity (arity 1 or 2) lifted to the hnfs; steps_t/u are the
    head-normalisation steps, prepended to the component's steps (prefixed with the component's position)"""
    sv, n = cert.sv, cert.nstates
    trans, U, n = _with_universal(list(cert.trans), sv, n)
    q1, q2 = cert.q1, cert.q2
    if arity == 1:                                       # S a: a at R
        P1, P2 = n, n + 1
        n += 2
        trans += [(sv, q1, P1), (sv, q2, P2)]
        new1, new2, pre = P1, P2, 'R'
    elif comp == 0:                                      # S a b: a at LR
        P1, P2, Q1, Q2 = n, n + 1, n + 2, n + 3
        n += 4
        trans += [(sv, q1, P1), (sv, q2, P2), (P1, sv, Q1), (P1, U, Q1), (P2, sv, Q2), (P2, U, Q2)]
        new1, new2, pre = Q1, Q2, 'LR'
    else:                                                # S a b: b at R
        P0, Q1, Q2 = n, n + 1, n + 2
        n += 3
        trans += [(sv, sv, P0), (sv, U, P0), (P0, q1, Q1), (P0, q2, Q2)]
        new1, new2, pre = Q1, Q2, 'R'
    C = _Completion(10**9, 10**9, 10**9, 1e9)
    for (a, b, r) in trans:
        C.add(a, b, r)
    return Cert(sv, tuple(sorted(set(trans))), tuple(sorted(C.common_pairs(sv))), new1, new2,
                tuple(steps_t) + tuple(pre + p for p in cert.steps_t),
                tuple(steps_u) + tuple(pre + p for p in cert.steps_u), cert.level + '^' + str(comp), n)


def hnf_separate(t, u, bud):
    """depth-first descent through hnf components (M15 hsep.py), base separator at each node; a Cert or None"""
    deadline = time.time() + bud.hnf_time
    nodes = [0]
    seen = set()

    def go(a, b, depth):
        if a == b or (a, b) in seen or nodes[0] >= bud.hnf_nodes or time.time() > deadline:
            return None
        seen.add((a, b))
        nodes[0] += 1
        ha, sa = head_normalise(a, bud.hnf_cap, bud.hnf_maxsize)
        hb, sb = head_normalise(b, bud.hnf_cap, bud.hnf_maxsize)
        if ha is None or hb is None:
            if depth == 0:
                return None
            c = separate(a, b, bud._replace(tmax=bud.hnf_tmax), bud.hnf_g_levels, bud.hnf_v_levels)
            return c
        aa, ab = spine(ha)[1], spine(hb)[1]
        if len(aa) != len(ab):
            return shape_cert(len(aa), len(ab), sa, sb)
        if not aa:
            return None
        if depth > 0:
            c = separate(ha, hb, bud._replace(tmax=bud.hnf_tmax), bud.hnf_g_levels, bud.hnf_v_levels)
            if c is not None:
                return c._replace(steps_t=tuple(sa) + c.steps_t, steps_u=tuple(sb) + c.steps_u)
        if depth >= bud.hnf_depth:
            return None
        for i, (x, y) in enumerate(zip(aa, ab)):
            if x == y:
                continue
            c = go(x, y, depth + 1)
            if c is not None:
                return lift(c, len(aa), i, sa, sb)
        return None
    return go(t, u, 0)


def ladder(t, u, k=4, budget=None):
    """the C33' ladder: (verdict, steps, cert), verdict in direct / reducts / hnf / unseparated"""
    bud = budget or Budget()
    c = separate(t, u, bud)
    if c is not None:
        return 'direct', 0, c
    for kk in bud.ks:
        if kk > k:
            break
        t2, st = lo_reduce(t, kk, bud.lo_maxsize)
        u2, su = lo_reduce(u, kk, bud.lo_maxsize)
        if (t2, u2) == (t, u):
            break
        c = separate(t2, u2, bud)
        if c is not None:
            c = c._replace(steps_t=tuple(st), steps_u=tuple(su))
            if not check(c, t, u):
                raise AssertionError('reducts certificate (k = %d) rejected by the independent checker' % kk)
            return 'reducts', kk, c
    c = hnf_separate(t, u, bud)
    if c is not None:
        if not check(c, t, u):
            raise AssertionError('hnf lifting produced a certificate the checker rejects')
        return 'hnf', max(len(c.steps_t), len(c.steps_u)), c
    return 'unseparated', None, None


# --- the independent checker (no code shared with the completion above) ------------------------------------------------
def _ck_contract_at(t, path):
    trail = []
    for c in path:
        if not isinstance(t, tuple):
            return None
        trail.append((t, c))
        t = t[0] if c == 'L' else t[1] if c == 'R' else None
        if t is None:
            return None
    if not (isinstance(t, tuple) and isinstance(t[0], tuple) and isinstance(t[0][0], tuple) and t[0][0][0] == 'S'):
        return None
    x, y, z = t[0][0][1], t[0][1], t[1]
    t = ((x, z), (y, z))
    for node, c in reversed(trail):
        t = (t, node[1]) if c == 'L' else (node[0], t)
    return t


def _ck_runs(sv, row, t, memo):
    """all states t can be in (Acc), as a set"""
    if t == 'S':
        return {sv}
    if not isinstance(t, tuple):
        return set()
    key = id(t)
    if key in memo:
        return memo[key][1]
    A = _ck_runs(sv, row, t[0], memo)
    B = _ck_runs(sv, row, t[1], memo)
    out = set()
    for a in A:
        for (b, r) in row.get(a, ()):
            if b in B:
                out.add(r)
    memo[key] = (t, out)     # keep t alive so id(t) is not reused
    return out


def check(cert, t, u):
    """TreeAut.lean's conditions on the recorded reducts: closedS, reachClosed, q1 ∈ runs t', q2 ∈ runs u',
    (q1, q2) ∉ reach"""
    try:
        sv, q1, q2 = int(cert.sv), int(cert.q1), int(cert.q2)
        row = {}
        for (a, b, r) in cert.trans:
            row.setdefault(int(a), []).append((int(b), int(r)))
        reach = set((int(a), int(b)) for (a, b) in cert.reach)
    except (TypeError, ValueError):
        return False
    for steps, which in ((cert.steps_t, 0), (cert.steps_u, 1)):
        x = t if which == 0 else u
        for p in steps:
            x = _ck_contract_at(x, p)
            if x is None:
                return False
        if which == 0:
            tt = x
        else:
            uu = x
    if (sv, sv) not in reach:      # cheap rejection first, before the indexes are built
        return False
    # closedS (indexed: by_arg[a][b] = targets of (a, b); tset = the transitions as a set)
    by_arg = {}
    for a, lst in row.items():
        g = by_arg[a] = {}
        for (b, r) in lst:
            g.setdefault(b, []).append(r)
    tset = set((a, b, r) for a, lst in row.items() for (b, r) in lst)
    for (qx, p2) in row.get(sv, ()):
        for (qy, p1) in row.get(p2, ()):
            for (qz, q) in row.get(p1, ()):
                As = by_arg[qx].get(qz, ()) if qx in by_arg else ()
                Bs = by_arg[qy].get(qz, ()) if qy in by_arg else ()
                if not any((a, b, q) in tset for a in As for b in Bs):
                    return False
    # reachClosed: for (a, a2), (b, b2) in reach and transitions (a, b) -> r, (a2, b2) -> r2, (r, r2) in reach.
    # Indexed: reach rows by first component (rr[b] = {b2}), transitions of a2 by argument (by_arg[a2][b2] = [r2]).
    rr = {}
    for (a, a2) in reach:
        rr.setdefault(a, set()).add(a2)
    for (a, a2) in reach:
        ra, g2 = row.get(a), by_arg.get(a2)
        if not ra or not g2:
            continue
        for (b, r) in ra:
            rb = rr.get(b)
            if not rb:
                continue
            rrow = rr.get(r, ())
            if len(rb) <= len(g2):
                hits = (g2[b2] for b2 in rb if b2 in g2)
            else:
                hits = (r2s for b2, r2s in g2.items() if b2 in rb)
            for r2s in hits:
                for r2 in r2s:
                    if r2 not in rrow:
                        return False
    # acceptance and disjointness
    if q1 not in _ck_runs(sv, row, tt, {}) or q2 not in _ck_runs(sv, row, uu, {}):
        return False
    return (q1, q2) not in reach


def check_ref(cert, t, u):
    """TreeAut.lean's conditions on the recorded reducts: closedS, reachClosed, q1 ∈ runs t', q2 ∈ runs u',
    (q1, q2) ∉ reach. The pre-Stage-454 checker (reference for the differential tests)."""
    try:
        sv, q1, q2 = int(cert.sv), int(cert.q1), int(cert.q2)
        row = {}
        for (a, b, r) in cert.trans:
            row.setdefault(int(a), []).append((int(b), int(r)))
        reach = set((int(a), int(b)) for (a, b) in cert.reach)
    except (TypeError, ValueError):
        return False
    for steps, which in ((cert.steps_t, 0), (cert.steps_u, 1)):
        x = t if which == 0 else u
        for p in steps:
            x = _ck_contract_at(x, p)
            if x is None:
                return False
        if which == 0:
            tt = x
        else:
            uu = x
    # closedS
    for (qx, p2) in row.get(sv, ()):
        for (qy, p1) in row.get(p2, ()):
            for (qz, q) in row.get(p1, ()):
                As = [a for (b, a) in row.get(qx, ()) if b == qz]
                Bs = [b2 for (b, b2) in row.get(qy, ()) if b == qz]
                if not any((b, q) in row.get(a, ()) for a in As for b in Bs):
                    return False
    # reachClosed
    if (sv, sv) not in reach:
        return False
    for (a, a2) in reach:
        for (b, r) in row.get(a, ()):
            for (b2, r2) in row.get(a2, ()):
                if (b, b2) in reach and (r, r2) not in reach:
                    return False
    # acceptance and disjointness
    if q1 not in _ck_runs(sv, row, tt, {}) or q2 not in _ck_runs(sv, row, uu, {}):
        return False
    return (q1, q2) not in reach


# --- CLI ----------------------------------------------------------------------------------------------------------------
def read_set(name):
    path = os.path.join(PROTO, SETS[name]) if name in SETS else name
    out = []
    for line in open(path):
        if not line.strip() or line.startswith('#'):
            continue
        a, b, lab = [x.strip() for x in line.split('|')]
        out.append((a, b, lab))
    return out


def census(setname, start, count, outp, budget=None, k=16):
    bud = budget or Budget()
    rows = read_set(setname)[start:start + count]
    with open(outp, 'a') as f:
        for i, (a, b, lab) in enumerate(rows):
            t, u = parse(a), parse(b)
            t0 = time.time()
            verdict, steps, cert = ladder(t, u, k, bud)
            dt = time.time() - t0
            rec = {'set': setname, 'i': start + i, 'label': lab, 'verdict': verdict, 'steps': steps,
                   'sec': round(dt, 2)}
            if cert is not None:
                rec.update(level=cert.level, states=cert.nstates, trans=len(cert.trans),
                           nsteps=[len(cert.steps_t), len(cert.steps_u)], checked=check(cert, t, u))
            else:
                rec['join'] = joinsearch(t, u)
            f.write(json.dumps(rec) + '\n')
            f.flush()
            print(start + i, lab, verdict, rec.get('level'), rec.get('states'), rec['sec'], flush=True)


def gen_fjb(outp):
    with open(outp, 'w') as f:
        f.write('# F(j, b) = T_j c (T_{b+1} c) S, c = S (S S) (S S), T_n x = (S S)^n x (M15 §4.2); generated by '
                'probes/stage447_sep.py gen-fjb\n')
        for j0 in (0, 1):
            for b in range(5):
                for gap in range(1, 9):
                    f.write('%s | %s | F(%d,%d) vs F(%d,%d) gap=%d\n'
                            % (show(fjb(j0 + gap, b)), show(fjb(j0, b)), j0 + gap, b, j0, b, gap))


def _load(path):
    return [json.loads(line) for line in open(path) if line.strip()]


def _stats(xs):
    xs = sorted(xs)
    if not xs:
        return '-'
    return '%d / %d / %d' % (xs[0], xs[len(xs) // 2], xs[-1])


def summary(paths):
    """the census tables (one block per JSONL file, then the F(j, b) grid)"""
    out = []
    for path in paths:
        recs = _load(path)
        name = recs[0]['set'] if recs else os.path.basename(path)
        groups = {}
        for r in recs:
            lab = r['label']
            key = lab.split(':')[0] + (':' + lab.split(':')[1] if ':' in lab and lab.startswith('P') else '')
            if name in ('saw', 'sawbig'):
                key = 'saw ' + lab.split()[1]
            if name == 'fjb':
                key = 'fjb'
            groups.setdefault(key, []).append(r)
        for key, rs in sorted(groups.items()):
            n = len(rs)
            by = {}
            for r in rs:
                by.setdefault(r['verdict'], []).append(r)
            lv = {}
            for r in rs:
                if 'level' in r:
                    tag = r['verdict'] + ':' + r['level'] + (('@k=%d' % r['steps']) if r['verdict'] == 'reducts' else '')
                    lv[tag] = lv.get(tag, 0) + 1
            uns = by.get('unseparated', [])
            out.append('%s [%s]: %d pairs; direct %d, after reducts %d, hnf lifting %d, unseparated %d (joined by BFS %d)'
                       % (name, key, n, len(by.get('direct', [])), len(by.get('reducts', [])), len(by.get('hnf', [])),
                          len(uns), sum(1 for r in uns if r.get('join') is True)))
            sep = [r for r in rs if 'level' in r]
            if sep:
                out.append('    states min/median/max %s; transitions max %d; all re-checked: %s; seconds max %.1f'
                           % (_stats([r['states'] for r in sep]), max(r['trans'] for r in sep),
                              all(r['checked'] for r in sep), max(r['sec'] for r in rs)))
                out.append('    levels: ' + ', '.join('%s %d' % kv for kv in sorted(lv.items())))
            for r in uns:
                out.append('    unseparated #%d %s join=%s' % (r['i'], r['label'], r.get('join')))
        if name == 'fjb':
            out.append('    F(j, b) grid (row b, column gap = j - j0; entry verdict/level/states):')
            for j0 in (0, 1):
                for b in range(5):
                    cells = []
                    for gap in range(1, 9):
                        lab = 'F(%d,%d) vs F(%d,%d) gap=%d' % (j0 + gap, b, j0, b, gap)
                        r = [x for x in recs if x['label'] == lab]
                        if not r:
                            cells.append('?')
                            continue
                        r = r[0]
                        cells.append('%s/%s/%s' % ({'direct': 'D', 'reducts': 'R', 'hnf': 'H',
                                                    'unseparated': '-'}[r['verdict']], r.get('level', '-'),
                                                   r.get('states', '-')))
                    out.append('      j0=%d b=%d  %s' % (j0, b, '  '.join(cells)))
    return '\n'.join(out)


def main(argv):
    if argv[0] == 'census':
        census(argv[1], int(argv[2]), int(argv[3]), argv[4])
    elif argv[0] == 'gen-fjb':
        gen_fjb(argv[1])
    elif argv[0] == 'summary':
        print(summary(argv[1:]))
    else:
        raise SystemExit('usage: census SET START COUNT OUT | gen-fjb OUT | summary JSONL...')


if __name__ == '__main__':
    main(sys.argv[1:])
