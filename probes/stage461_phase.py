# Stage 461, Task 1: the stream-phase rung (docs/rta97-r27-recon-2026-12-07.md; notes §53).
#
# Promotes R27's scratch (probes/prototypes/stage460/phiabs.py, uniform.py) to a tested, certificate-producing probe.
#
# The invariant [paper]. Write E(s) = F(j+1, b, y) for the engine of saw2 state s = (j, b) (stage452_sets.saw2E) and
# n(j, b) = b(b+1)/2 - 1 + b - j for the round index of s from (1, 1) (`round_index`; one saw2Next step adds one). One
# round of the head stream adds q items, so for a stream term E(s) a_1 .. a_k the stream phase
#     phi = k - q n(s) mod M
# is constant along the head stream (a reset F(0, b) -> F(b+3, b+1) adds no items and keeps n). For an engine pair
# (s, s + p), phi(t) - phi(u) = q p mod M, nonzero whenever M does not divide q p.
#
# * `PhiAbs(K, thr, per, ys, mode, M, q)`: stage453_period.TAbs(K, thr = 1, per = 2M) with
#     - an atom 'c' for c = S (S S) (S S) (tower bases survive the depth-K truncation);
#     - an engine rule: ((A, B), y') with A in {'c', ('T', h, 'c')}, B = ('T', h_b, 'c') and y' in `ys` (the values
#       of y and its first lo-reducts, `yset`) is the atom ('Z', phase_of_engine(J, b, q, M)), J = height of A
#       (0 for 'c'), b = h_b - 1. Towers are kept mod 2M, so n(J - 1, b) mod M is determined;
#     - ('Z', phi) x = ('Z', phi + 1 mod M): the items of a stream term are inert for its head.
#   mode 'none' is the phase-off control: every engine is ('Z', 0) (applications still count).
#   A homomorphism into a finite algebra, hence a deterministic automaton.
# * `phase_separate(t, u, y, q, K, M, mode, caps, closure) -> PhaseResult`: the per-pair completion `tcomplete_z`
#   (stage453_period.tcomplete's GF naming, but ONE state per Z value: no exact tag, no origin). Verdicts:
#     'same'      t and u run to one state;
#     'merged'    (q1, q2) lies in the common-pair closure;
#     'cap'       a completion cap (Caps) or stage447_sep.AntichainCap was hit: no verdict;
#     'separated' ONLY after stage447_sep.check(cert, t, u) accepted the certificate (PhaseResult.cert).
#   A certificate that check rejects is a defect: RuntimeError (fail fast), never a verdict.
# * `uniform_build(y, q, K, M, caps)`: ONE pair-independent automaton per y. States are abstract values only, seeded
#   by the engines F(J, b, y), J <= 2M+1, b <= 4M+1 (every tower class mod 2M), completed, closed once (bitset
#   common_pairs). `uniform_row(aut, t, u)` runs a pair read-only through it and checks a separation with the row's
#   own q1, q2; `uniform_rows(yname, K, M, caps)` does every stage452_kcensus engine row of that y.
# * CLI (from probes/), JSON lines on stdout:
#     pair Y J1.B1~J2.B2 [K [M [MODE]]]     phase_separate on that engine row (defaults K = 4, M = 2, MODE n)
#     uniform Y K M                         uniform_rows; one line per row, then a summary line
# * The abstraction is pluggable (Stage 462): phase_separate, uniform_build and uniform_rows take an optional
#   `abstraction` factory f(y, q, K, M, mode) -> a PhiAbs-like object (leaf / app / cut, attributes K and M). The
#   default `phiabs` is the PhiAbs above, so every Stage 461 behaviour is unchanged; stage462_yatom supplies PhiAbsY.
#
# Soundness never depends on the abstraction or on the paper reading: stage447_sep.check re-verifies TreeAut.lean's
# conditions on the exact pair. Memory: every completion and value memo is local to one call (or one UniformAut).
import json
import math
import sys
from typing import Callable, NamedTuple, Optional

import stage447_sep as P
import stage452_kcensus as KC
import stage452_sets as T
import stage453_period as PP

sys.setrecursionlimit(100000)

MODES = ('n', 'none')
CLOSURES = ('antichain', 'bitset')
C_VAL = ('S', ('S', 'S'))           # the value of S (S S); applied to ('S', 'S') it is the atom 'c'


# --- the round index and the phase ------------------------------------------------------------------------------------
def round_index(j, b):
    """n(j, b) = b(b+1)/2 - 1 + b - j: the number of saw2Next steps from (1, 1) to (j, b) (extended to j = -1)"""
    return b * (b + 1) // 2 - 1 + b - j


def phase_of_engine(J, b, q, M):
    """the phase of the bare engine F(J, b, y) = saw2E y (J - 1, b): -q n(J - 1, b) mod M"""
    return (-q * round_index(J - 1, b)) % M


# --- the abstraction --------------------------------------------------------------------------------------------------
class PhiAbs(PP.TAbs):
    """TAbs(K, thr = 1, per = 2M) + atom 'c' + stream-phase atoms ('Z', phi)"""

    def __init__(self, K, thr, per, ys, mode='n', M=2, q=3):
        super().__init__(K, thr, per)
        if mode not in MODES:
            raise ValueError('PhiAbs: mode must be one of %r, got %r' % (MODES, mode))
        if M < 1 or thr != 1 or per <= 0 or per % (2 * M) != 0:
            raise ValueError('PhiAbs: the phase needs J mod M and b mod 2M: thr == 1 and per a positive multiple of '
                             '2M, got thr=%r per=%r M=%r' % (thr, per, M))
        self.ys = frozenset(ys)     # the values of y and its lo-reducts (yset)
        self.mode, self.M, self.q = mode, M, q

    def _engine_phase(self, A, B):
        if self.mode == 'none':
            return 0
        J = 0 if A == 'c' else A[1]          # a class h (1..per) is congruent to the tower height mod per
        return phase_of_engine(J, B[1] - 1, self.q, self.M)

    def _is_engine(self, p, q):
        if not (isinstance(p, tuple) and len(p) == 2 and p[0] != 'T') or q not in self.ys:
            return False
        A, B = p
        a_ok = A == 'c' or (isinstance(A, tuple) and A[0] == 'T' and A[2] == 'c')
        b_ok = isinstance(B, tuple) and B[0] == 'T' and B[2] == 'c' and B[1] >= 1
        return a_ok and b_ok

    def app(self, p, q):
        if isinstance(p, tuple) and p[0] == 'Z':
            return ('Z', (p[1] + 1) % self.M)
        if p == C_VAL and q == ('S', 'S'):
            return 'c'
        if self._is_engine(p, q):
            return ('Z', self._engine_phase(*p))
        return super().app(p, q)

    def cut(self, v, k):
        if k == 0:
            return '*'
        if v in ('S', '*', 'c') or v[0] == 'Z':
            return v
        if v[0] == 'T':
            return ('T', v[1], self.cut(v[2], k - 1))
        return (self.cut(v[0], k - 1), self.cut(v[1], k - 1))


def yset(y, K, per=4, nred=6):
    """the abstract values of y and its first lo-reducts (at most `nred` terms), under PhiAbs(K, 1, per) with no
    engine rule (ys empty), so a y containing c or a tower is valued exactly as the automaton values it"""
    ab = PhiAbs(K, 1, per, (), 'n', per // 2, 0)
    memo = {}

    def av(z):
        if z == P.S:
            return ab.leaf()
        r = memo.get(z)
        if r is None:
            r = memo[z] = ab.app(av(z[0]), av(z[1]))
        return r
    out = set()
    x = y
    for _ in range(nred):
        out.add(av(x))
        p = P.lo_path(x)
        if p is None:
            break
        x = P.step_at(x, p)
    return out


def phiabs(y, q, K, M, mode='n'):
    """the default abstraction factory: PhiAbs(K, 1, 2M, yset(y, K, 2M), mode, M, q)"""
    return PhiAbs(K, 1, 2 * M, yset(y, K, 2 * M), mode, M, q)


def _untower(x):
    n = 0
    while x != P.C_NUM:
        if x == P.S or x[0] != (P.S, P.S):
            return None
        x, n = x[1], n + 1
    return n


def engine_head(x, y):
    """(J, b, k) if x = F(J, b, y) a_1 .. a_k syntactically (y exact), else None"""
    k = 0
    while x != P.S:
        if x[0] != P.S and x[0][0] != P.S and x[1] == y:
            (A, B) = x[0]
            J, hb = _untower(A), _untower(B)
            if J is not None and hb is not None and hb >= 1:
                return J, hb - 1, k
        x, k = x[0], k + 1
    return None


# --- the per-pair completion ------------------------------------------------------------------------------------------
def tcomplete_z(t, u, ab, caps):
    """stage453_period.tcomplete with ONE state per Z value ('Zst', ('Z', phi)); (completion, sv, q1, q2); raises
    stage447_sep.Cap past a cap"""
    C = P._Completion(caps.maxst, caps.maxtr, caps.maxcf, math.inf)

    def st(tag, v):
        if isinstance(v, tuple) and v[0] == 'Z':
            return C.sid(('Zst', v))
        return C.sid((tag, v))
    sv = st(('i', P.S), ab.leaf())
    memo = {}

    def val(x):
        if x == P.S:
            return sv
        r = memo.get(x)
        if r is None:
            p, q = val(x[0]), val(x[1])
            r = memo[x] = st(('i', x), ab.app(C.V[p][1], C.V[q][1]))
            C.add(p, q, r)
        return r
    q1, q2 = val(t), val(u)

    def name(q, side, av):                      # GF origin naming; a Z state names like a contractum without origin
        g = C.V[q][0]
        if g == 'Zst':
            return st(('n', q, ''), av)
        if g[0] == 'i':
            return st(('n', q, side), av)
        return st(('n', g[1], ''), av)

    def fix(qx, qy, qz, q):                     # S x y z -> x z (y z) into q
        n1 = name(q, 'L', ab.app(C.V[qx][1], C.V[qz][1]))
        n2 = name(q, 'R', ab.app(C.V[qy][1], C.V[qz][1]))
        C.add(qx, qz, n1)
        C.add(qy, qz, n2)
        C.add(n1, n2, q)
    C.run(sv, fix)
    return C, sv, q1, q2


class PhaseResult(NamedTuple):
    verdict: str                     # 'separated' | 'same' | 'merged' | 'cap' | 'uncovered'
    cert: Optional[P.Cert] = None    # only when 'separated' (check accepted it)
    states: Optional[int] = None
    trans: Optional[int] = None
    reach: Optional[int] = None      # |reach| when the full closure was computed
    v1: object = None                # the abstract values of q1, q2
    v2: object = None
    reason: Optional[str] = None     # the cap, when 'cap'


def phase_separate(t, u, y, q, K=4, M=2, mode='n', caps=None, closure='antichain', abstraction=None):
    if closure not in CLOSURES:
        raise ValueError('phase_separate: closure must be one of %r, got %r' % (CLOSURES, closure))
    caps = caps or PP.Caps()
    ab = (abstraction or phiabs)(y, q, K, M, mode)
    try:
        C, sv, q1, q2 = tcomplete_z(t, u, ab, caps)
    except P.Cap as e:
        return PhaseResult('cap', reason=str(e))
    base = dict(states=len(C.V), trans=C.ntr, v1=C.V[q1][1], v2=C.V[q2][1])
    if q1 == q2:
        return PhaseResult('same', **base)
    if closure == 'antichain':
        try:
            masks, _, hit = C.antichain_closure(sv, (q1, q2))
        except P.AntichainCap as e:
            return PhaseResult('cap', reason=str(e), **base)
        if hit is not None:
            return PhaseResult('merged', **base)
        reach = P.antichain_reach(masks)        # hit None: the full antichain, reach exact
    else:
        reach, hit = C.common_pairs_until(sv, (q1, q2))
        if hit:
            return PhaseResult('merged', **base)
    trans = tuple(sorted((a, b, r) for (a, b), rs in C.D.items() for r in rs))
    cert = P.Cert(sv, trans, tuple(sorted(reach)), q1, q2, (), (),
                  'phase:K=%d,M=%d,%s' % (K, M, mode), len(C.V))
    if P.check(cert, t, u) is not True:
        raise RuntimeError('phase_separate: stage447_sep.check rejected the certificate (K=%d, M=%d, mode=%s, '
                           'states=%d, q1=%d, q2=%d)' % (K, M, mode, len(C.V), q1, q2))
    return PhaseResult('separated', cert=cert, reach=len(reach), **base)


# --- the uniform automaton --------------------------------------------------------------------------------------------
class UniformAut(NamedTuple):
    ab: PhiAbs
    C: object                        # the completed stage447_sep._Completion (states ('v', value))
    sv: int
    trans: tuple
    reach: frozenset
    run: Callable                    # term -> its value state (read-only; ValueError outside the automaton)


class UniformRow(NamedTuple):
    n: Optional[int]
    p: Optional[int]
    lab: Optional[str]
    verdict: str                     # 'separated' | 'same' | 'merged' | 'cap' | 'uncovered'
    checked: Optional[bool]          # True for 'separated' (check accepted), else None
    v1: object = None
    v2: object = None


def uniform_build(y, q, K, M, caps=None, abstraction=None):
    """the pair-independent PhiAbs automaton of y (or of `abstraction`'s); raises stage447_sep.Cap past a cap"""
    caps = caps or PP.Caps()
    ab = (abstraction or phiabs)(y, q, K, M, 'n')
    C = P._Completion(caps.maxst, caps.maxtr, caps.maxcf, math.inf)
    sv = C.sid(('v', ab.leaf()))
    memo = {}

    def seed(x):
        if x == P.S:
            return sv
        r = memo.get(x)
        if r is None:
            a, b = seed(x[0]), seed(x[1])
            r = memo[x] = C.sid(('v', ab.app(C.V[a][1], C.V[b][1])))
            C.add(a, b, r)
        return r
    for J in range(2 * M + 2):
        for b in range(4 * M + 2):
            seed(P.fjb(J, b, y))

    def fix(qx, qy, qz, q):
        n1 = C.sid(('v', ab.app(C.V[qx][1], C.V[qz][1])))
        n2 = C.sid(('v', ab.app(C.V[qy][1], C.V[qz][1])))
        C.add(qx, qz, n1)
        C.add(qy, qz, n2)
        C.add(n1, n2, q)
    C.run(sv, fix)
    reach = frozenset(C.common_pairs(sv))
    trans = tuple(sorted((a, b, r) for (a, b), rs in C.D.items() for r in rs))

    def run(x):
        """the value state of x, without growing the automaton"""
        rmemo = {}

        def go(z):
            if z == P.S:
                return sv
            r = rmemo.get(z)
            if r is None:
                a, b = go(z[0]), go(z[1])
                r = C.I.get(('v', ab.app(C.V[a][1], C.V[b][1])))
                if r is None or r not in C.D.get((a, b), ()):
                    raise ValueError('uniform automaton: no transition (%d, %d) -> value of %s' % (a, b, P.show(z)))
                rmemo[z] = r
            return r
        return go(x)
    return UniformAut(ab, C, sv, trans, reach, run)


def uniform_row(aut, t, u, n=None, p=None, lab=None):
    q1, q2 = aut.run(t), aut.run(u)
    v1, v2 = aut.C.V[q1][1], aut.C.V[q2][1]
    if q1 == q2:
        return UniformRow(n, p, lab, 'same', None, v1, v2)
    if (q1, q2) in aut.reach:
        return UniformRow(n, p, lab, 'merged', None, v1, v2)
    cert = P.Cert(aut.sv, aut.trans, tuple(sorted(aut.reach)), q1, q2, (), (),
                  'phase-uniform:K=%d,M=%d' % (aut.ab.K, aut.ab.M), len(aut.C.V))
    if P.check(cert, t, u) is not True:
        raise RuntimeError('uniform_row: stage447_sep.check rejected the certificate (%s, n=%r, p=%r)' % (lab, n, p))
    return UniformRow(n, p, lab, 'separated', True, v1, v2)


def kernel_y(name):
    """the stage452_sets.KernelY named `name` (term, q, ...)"""
    for k in T.kernel_ys():
        if k.name == name:
            return k
    raise KeyError(name)


def _short(sa, sb):
    return '%d.%d~%d.%d' % (sa[0], sa[1], sb[0], sb[1])


def y_rows(yname):
    """[(n, p, lab, t, u)] of the stage452_kcensus engine rows of y, lab = 'j1.b1~j2.b2'"""
    out = []
    for s, i, a, b, lab in KC.rows():
        y, n, p, sa, sb = KC.parse_label(lab)
        if y == yname:
            out.append((n, p, _short(sa, sb), P.parse(a), P.parse(b)))
    return out


def engine_row(yname, lab):
    """(t, u) of the engine row of y labelled 'j1.b1~j2.b2'"""
    for n, p, short, t, u in y_rows(yname):
        if short == lab:
            return t, u
    raise KeyError((yname, lab))


def uniform_rows(yname, K, M, caps=None, abstraction=None):
    k = kernel_y(yname)
    rows = y_rows(yname)
    try:
        aut = uniform_build(k.term, k.q, K, M, caps, abstraction)
    except P.Cap:
        return [UniformRow(n, p, lab, 'cap', None) for n, p, lab, t, u in rows]
    return [_uniform_row_or_uncovered(aut, t, u, n, p, lab) for n, p, lab, t, u in rows]


def _uniform_row_or_uncovered(aut, t, u, n, p, lab):
    """uniform_row, except that a term the finished automaton does not cover (ValueError from aut.run) gives an
    explicit 'uncovered' row instead of aborting the whole y; never a separation"""
    try:
        return uniform_row(aut, t, u, n, p, lab)
    except ValueError:
        return UniformRow(n, p, lab, 'uncovered', None)


# --- CLI ------------------------------------------------------------------------------------------------------------
def _show(v):
    return v if v is None else str(v)


def main(argv):
    if len(argv) >= 3 and argv[0] == 'pair' and len(argv) <= 6:
        yname, lab = argv[1], argv[2]
        K = int(argv[3]) if len(argv) > 3 else 4
        M = int(argv[4]) if len(argv) > 4 else 2
        mode = argv[5] if len(argv) > 5 else 'n'
        k = kernel_y(yname)
        t, u = engine_row(yname, lab)
        r = phase_separate(t, u, k.term, k.q, K=K, M=M, mode=mode)
        print(json.dumps(dict(y=yname, lab=lab, K=K, M=M, mode=mode, q=k.q, verdict=r.verdict,
                              checked=True if r.verdict == 'separated' else None, states=r.states, trans=r.trans,
                              reach=r.reach, v1=_show(r.v1), v2=_show(r.v2), reason=r.reason), sort_keys=True),
              flush=True)
    elif len(argv) == 4 and argv[0] == 'uniform':
        yname, K, M = argv[1], int(argv[2]), int(argv[3])
        res = uniform_rows(yname, K, M)
        for r in res:
            print(json.dumps(dict(y=yname, K=K, M=M, n=r.n, p=r.p, lab=r.lab, verdict=r.verdict, checked=r.checked,
                                  v1=_show(r.v1), v2=_show(r.v2)), sort_keys=True), flush=True)
        nsep = sum(1 for r in res if r.verdict == 'separated')
        print(json.dumps(dict(y=yname, K=K, M=M, rows=len(res), separated=nsep), sort_keys=True), flush=True)
    else:
        raise SystemExit('usage: pair Y J1.B1~J2.B2 [K [M [MODE]]] | uniform Y K M')


if __name__ == '__main__':
    main(sys.argv[1:])
