# Stage 453, Task 2: the period rung (docs/superpowers/specs/2026-12-06-period-rung-design.md, Goal 2).
#
# Promotes R20's scratch (probes/prototypes/stage453/tabs.py; docs/rta97-r20-recon-2026-12-06.md §1b, §2) to a tested,
# certificate-producing separator for stage447_sep tuple terms.
#
# * `TAbs(K, thr, per)`: the tower-collapsing abstraction. A value is '*', 'S', an application (v, w), or a tower node
#   ('T', h, base). Applying S S to ('T', h, x) gives ('T', cls(h + 1), x); applying S S to any other value v gives
#   ('T', cls(1), v); cls(h) = h for h < thr, else thr + (h - thr) mod per. The result is truncated at depth K (a tower
#   node counts one level). A homomorphism into a finite algebra, hence a deterministic automaton.
# * `period_separate(t, u, K, m, thr=1, caps=None) -> (verdict, info)`: the per-pair completion (GF's exact subterm
#   tags and origin naming, h = 0, crossed with TAbs(K, thr, m) in place of trunc_K), completed by
#   stage447_sep._Completion. Verdicts:
#     'same'      t and u run to one state;
#     'merged'    (q1, q2) lies in the common-pair closure `reach`;
#     'cap'       a completion cap (states / transitions / configurations) was hit: no verdict;
#     'separated' ONLY after stage447_sep.check(cert, t, u) accepted the certificate (info['cert']);
#     'rejected'  check refused the certificate (a defect, reported, never dropped; no cert in info).
#   No verdict depends on time (the completion's time limit is infinite; the caps are counts).
#   closure='bitset' (default): the Stage 454 bitset closure (common_pairs_until). closure='antichain' (Stage 458,
#   opt-in): the merged test is the antichain early exit (antichain_closure with target); when not merged the
#   certificate's reach is the FULL antichain closure (= common_pairs_ref, the same certificate as the default).
#   Past stage447_sep.ANTICHAIN_MAXTERMS the antichain closure raises AntichainCap, reported as 'cap'.
#   Soundness never depends on the abstraction: check re-verifies TreeAut.lean's conditions on the exact pair.
# * `PERIOD_LADDER`, `period_fast(t, u, ladder, caps)`: the first separating rung (K-major, cheapest first);
#   dict(verdict, K, m, states, cert, tries). Not separated: 'rejected' if a rung was rejected, else 'cap' if a rung
#   capped, else 'merged' (every rung finished without separation; 'same' rungs included).
# * CLI (from probes/):  run SET OUT [START [COUNT]]   one JSONL record per row (Stage 452 census fields + K, m,
#   tries); SET 'engine' = the Stage 452 engine rows (stage452_kcensus.rows(), 2,772 rows), else a row file.
#
# Memory: every completion (and its value memo) is local to one period_separate call.
import json
import math
import sys
import time
from typing import NamedTuple

import stage447_sep as P
import stage452_kcensus as KC

sys.setrecursionlimit(100000)


class Caps(NamedTuple):
    maxst: int = 60_000
    maxtr: int = 1_500_000
    maxcf: int = 15_000_000


PERIOD_LADDER = [(K, m) for K in (4, 5, 6) for m in (2, 3, 4, 5)]


class TAbs:
    """the tower-collapsing abstraction: heights of (S S)^h x mod per above thr, depth-K truncation"""

    def __init__(self, K, thr, per):
        if K < 1 or thr < 0 or per < 0:
            raise ValueError('TAbs(K >= 1, thr >= 0, per >= 0), got (%r, %r, %r)' % (K, thr, per))
        self.K, self.thr, self.per = K, thr, per

    def cls(self, h):
        if self.per == 0:
            return min(h, self.thr)
        if h < self.thr:
            return h
        return self.thr + (h - self.thr) % self.per

    def cut(self, v, k):
        if k == 0:
            return '*'
        if v == 'S' or v == '*':
            return v
        if v[0] == 'T':
            return ('T', v[1], self.cut(v[2], k - 1))
        return (self.cut(v[0], k - 1), self.cut(v[1], k - 1))

    def leaf(self):
        return 'S'

    def app(self, p, q):
        if p == ('S', 'S'):
            if isinstance(q, tuple) and q[0] == 'T':
                v = ('T', self.cls(q[1] + 1), q[2])
            else:
                v = ('T', self.cls(1), q)
        else:
            v = (p, q)
        return self.cut(v, self.K)


def tcomplete(t, u, ab, caps):
    """the completed automaton: (completion, sv, q1, q2); raises stage447_sep.Cap past a cap"""
    C = P._Completion(caps.maxst, caps.maxtr, caps.maxcf, math.inf)
    sv = C.sid((('i', P.S), ab.leaf()))
    memo = {}

    def val(x):
        if x == P.S:
            return sv
        r = memo.get(x)
        if r is None:
            p, q = val(x[0]), val(x[1])
            r = memo[x] = C.sid((('i', x), ab.app(C.V[p][1], C.V[q][1])))
            C.add(p, q, r)
        return r
    q1, q2 = val(t), val(u)

    def name(q, side, av):                      # GF origin naming (h = 0): a subterm state names by (q, side),
        g = C.V[q][0]                           # a contractum state by its origin
        if g[0] == 'i':
            return C.sid((('n', q, side), av))
        return C.sid((('n', g[1], ''), av))

    def fix(qx, qy, qz, q):                     # S x y z -> x z (y z) into q
        n1 = name(q, 'L', ab.app(C.V[qx][1], C.V[qz][1]))
        n2 = name(q, 'R', ab.app(C.V[qy][1], C.V[qz][1]))
        C.add(qx, qz, n1)
        C.add(qy, qz, n2)
        C.add(n1, n2, q)
    C.run(sv, fix)
    return C, sv, q1, q2


CLOSURES = ('bitset', 'antichain')


def period_separate(t, u, K, m, thr=1, caps=None, closure='bitset'):
    if closure not in CLOSURES:
        raise ValueError('period_separate: closure must be one of %r, got %r' % (CLOSURES, closure))
    caps = caps or Caps()
    try:
        C, sv, q1, q2 = tcomplete(t, u, TAbs(K, thr, m), caps)
    except P.Cap as e:
        return 'cap', {'reason': str(e)}
    info = {'states': len(C.V), 'trans': C.ntr}
    if q1 == q2:
        return 'same', info
    if closure == 'antichain':
        try:
            masks, _, hit = C.antichain_closure(sv, (q1, q2))  # early exit on a term whose runs hold q1 and q2
        except P.AntichainCap as e:
            return 'cap', dict(info, reason=str(e))      # keep states / trans next to the reason
        if hit is not None:
            return 'merged', info
        reach = P.antichain_reach(masks)                # hit None: masks is the full antichain, reach exact
    else:
        reach, hit = C.common_pairs_until(sv, (q1, q2))     # decide 'merged' before building the certificate; the
        if hit:                                             # closure stops early once (q1, q2) is in it (Stage 454)
            return 'merged', info
    # not hit: `reach` is the FULL closure (= C.common_pairs(sv)), as the certificate needs
    trans = tuple(sorted((a, b, r) for (a, b), rs in C.D.items() for r in rs))     # = C.cert, reach computed once
    cert = P.Cert(sv, trans, tuple(sorted(reach)), q1, q2, (), (), 'period:K=%d,m=%d,thr=%d' % (K, m, thr), len(C.V))
    if P.check(cert, t, u) is not True:
        return 'rejected', info
    info['cert'] = cert
    return 'separated', info


def period_fast(t, u, ladder=PERIOD_LADDER, caps=None):
    tries = []
    for K, m in ladder:
        v, info = period_separate(t, u, K, m, caps=caps)
        tries.append([K, m, v, info.get('states', info.get('reason'))])
        if v == 'separated':
            return dict(verdict=v, K=K, m=m, states=info['states'], cert=info['cert'], tries=tries)
    vs = {x[2] for x in tries}
    verdict = 'rejected' if 'rejected' in vs else 'cap' if 'cap' in vs else 'merged'
    return dict(verdict=verdict, K=None, m=None, states=None, cert=None, tries=tries)


def tamper(cert):
    """the certificate with ONE transition edited (test helper): the first transition into q1 is redirected to the
    EXISTING state q2 (a wrong state, not a fresh one)"""
    trans = list(cert.trans)
    i = next(k for k, (a, b, r) in enumerate(trans) if r == cert.q1)
    a, b, _ = trans[i]
    if (a, b, cert.q2) in cert.trans:
        raise ValueError('tamper: (%d, %d, q2) already present; the edit would delete a transition' % (a, b))
    trans[i] = (a, b, cert.q2)
    return cert._replace(trans=tuple(sorted(trans)))


# --- CLI ----------------------------------------------------------------------------------------------------------------
def rows(setname):
    if setname == 'engine':
        return KC.rows()
    return [(setname, i, a, b, lab) for i, (a, b, lab) in enumerate(P.read_set(setname))]


def record(s, i, a, b, lab, ladder=PERIOD_LADDER, caps=None):
    t, u = P.parse(a), P.parse(b)
    try:
        rec = KC._base(s, i, lab, t, u)
    except ValueError:                          # not an engine label
        rec = {'set': s, 'i': i, 'label': lab, 'size': [P.size(t), P.size(u)]}
    t0 = time.time()
    r = period_fast(t, u, ladder, caps)
    rec.update(verdict=r['verdict'], K=r['K'], m=r['m'], states=r['states'], tries=r['tries'])
    if r['verdict'] == 'separated':
        rec['checked'] = True                   # period_separate returned it only after stage447_sep.check
    rec['sec'] = round(time.time() - t0, 2)     # reported only
    return rec


def run(setname, out, start=0, count=None, caps=None):
    rs = rows(setname)
    rs = rs[start:] if count is None else rs[start:start + count]
    with open(out, 'a') as f:
        for s, i, a, b, lab in rs:
            rec = record(s, i, a, b, lab, caps=caps)
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()
            print(rec.get('y'), rec.get('n'), rec.get('p'), rec['verdict'], rec['K'], rec['m'], rec['states'],
                  rec['sec'], flush=True)


def main(argv):
    if argv and argv[0] == 'run' and 3 <= len(argv) <= 5:
        run(argv[1], argv[2], int(argv[3]) if len(argv) > 3 else 0, int(argv[4]) if len(argv) > 4 else None)
    else:
        raise SystemExit('usage: run SET OUT [START [COUNT]]')


if __name__ == '__main__':
    main(sys.argv[1:])
