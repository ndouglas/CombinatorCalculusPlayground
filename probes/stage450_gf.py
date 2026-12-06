# Stage 450: GF, the exposure-tracking separator, and DESC-GF (Stage 449's DESC with GF at the root and every node).
#
# Promotes O17's scratch (probes/prototypes/stage450/gf.py, gfgen.py, descgf.py; docs/rta97-o17-recon-2026-12-05.md,
# "The abstraction, stated precisely (GF)") to a committed, tested probe with DETERMINISTIC caps only (O17 used a 10 s
# wall clock per completion; here every completion is capped by states, transitions and S-configurations, and no
# verdict depends on timing).
#
# * GF (h, K, W): Stage 447's origin-naming completion G_h in product with the value automaton
#   alpha = alpha_{K,E,W} of stage447_sep._Abs, where W is a finite set of watched normal forms (W ⊆ NF \ {S}) and
#   E = all subterms of W:
#     alpha(v) = (tag(v), trunc_K(v), flags(v)); tag(v) = v iff v ∈ E (exact tags on the watched NFs' subterms);
#     trunc_K = depth-K truncation with each w_i ∈ W an atom W_i (constant for K = 0); flags(v) ⊆ W = the watched NFs
#     occurring in v UNAPPLIED: flags(f a) = flags(a) ∪ (flags(f) \ {w : tag f = w}) ∪ {w : tag(f a) = w}.
#   States are (g, alpha-value) with g a G_h origin name: ('i', s) for each subterm s of t or u (exact runs of t and u),
#   or ('n', q0, sigma) for an initial state q0 and sigma ∈ {L, R}^{<=h}. An unclosed S-configuration
#   sv·qx -> p2, p2·qy -> p1, p1·qz -> q gets n1 = (name(q, L), alpha(qx)·alpha(qz)), n2 = (name(q, R),
#   alpha(qy)·alpha(qz)) and qx·qz -> n1, qy·qz -> n2, n1·n2 -> q; name(q, s) = ('n', q, s) for initial q, else
#   ('n', q0, (sigma s)[-h:]). Separated iff (q_t, q_u) is not in the least pair set containing (sv, sv) closed under
#   paired transitions; the result is a TreeAut.lean `Aut` certificate checked by stage447_sep.check.
#   With W = () and K = 0, alpha is constant and GF(h) is exactly G_h: state i of GF is (state i of G_h, the constant
#   alpha value), with the same transitions (tested). Termination: origin names are finite and alpha has finite image.
# * Watch rule (O17's generic rule, gfgen.watch; no twin knowledge): walk t and u in parallel over the positions where
#   they differ; keep a position when both subterms there are NFs and the difference BRANCHES (both child pairs differ,
#   or one child pair is S-vs-application). W = the NFs at the kept positions (not S), ordered largest first (ties by
#   show), at most WATCH_CAP = 8. If nothing is kept, W = the 6 largest NFs in sub(t) △ sub(u) (Stage 447's Wd),
#   capped likewise.
# * The ladder: rungs (h, K) in the order ladder(n) = O17's (0,0), (0,1), (1,0), (0,2), (1,2), (2,0), (2,2), (3,0),
#   then all remaining (h, K) by h + K = 3, 4, ... (K ascending); gf_separate tries the first bounds.gf_rungs rungs and
#   returns the first separation.
# * `gf_separate(t, u, watch=None, bounds=None, ladder=None)`: GF on the given pair (watch None = the generic rule);
#   a GFResult ('separated' with a checked stage447_sep.Cert, or 'undecided' with the bounds hit: gf_states,
#   gf_trans, gf_configs for capped rungs, and ALWAYS gf_rungs when no rung separated -- a longer ladder might).
# * `desc_gf(t, u, bounds)`: three phases, the first decision wins (stats['phase']):
#     'GF-root': GF on the ORIGINAL pair (leaf kind 'GF-root', empty path);
#     'G0':      exactly DESC-G0's search (stage449_desc._Search, imported, unmodified, the same pass loop);
#     'GF':      the same descent with the leaf separator "G0, else the GF ladder" at every node (_GFSearch; the
#                pure memo tables of phase G0 are shared). Leaf kinds stay L2 / L3-hnf / L3-div; the leaf's `level`
#                says G0 or GF<h>.<K>; LEAF_KINDS = stage449_desc.LEAF_KINDS + ('GF-root',).
#   CONTAINMENT: desc_gf(t, u, b) returns `separated` whenever desc_g0(t, u, b) does (same bounds, hence the same
#   dovetail round or an earlier one), because phase G0 IS desc_g0's search: a GF leaf can never pre-empt a DESC-G0
#   descent (in phase GF a GF leaf returns before descending, and if a parent lift then rejects it the branch is lost
#   there -- but phase G0 has already run that descent). If desc_g0 is convertible, desc_gf is convertible or
#   separated by GF-root (the latter only on a genuinely non-joinable pair, since every certificate is checked).
#   Hence C36 (DESC-G0) implies C36-GF. Tested on 25 Stage 449 DESC-G0 separations, and desc_gf returns desc_g0's
#   byte-identical certificate when GF-root fails.
#   Certificates are Stage 449's JSON format (stage449_desc.Cert, FORMAT 'stage449-desc-g0/1'), so
#   stage449_desc.recheck re-checks them; every `separated` is re-checked by stage447_sep.check on the ORIGINAL pair
#   before it is returned; `convertible` only via a replayed common reduct; otherwise undecided(bounds hit). Since a
#   failed gf_separate reports gf_rungs, desc_gf on t != u never returns `exhausted` (only undecided).
# * `desc_gf_dovetail(t, u, max_round=None)`: desc_gf(t, u, bounds_for(B)) for B = 1, 2, ...; bounds_for extends
#   stage449_desc.bounds_for with GF caps, every bound strictly increasing in B (B = 1: O17's 8 rungs and 20,000
#   states).
# * CLI:  run SET START COUNT OUT [--dovetail R] [--max-depth N ... --gf-rungs N --gf-max-states N --gf-max-trans N
#                                                --gf-max-configs N]
#         recheck FILE              (as stage449_desc recheck: JSONL records bound to their input-set row)
#
# Memory: single process; one GF completion at a time (<= gf_max_trans transitions); run chunks under
# memguard.sh 3000 timeout 900.
import json
import math
import sys
import time
from typing import NamedTuple

import stage447_sep as P
import stage449_desc as D

WATCH_CAP = 8
O17_LADDER = ((0, 0), (0, 1), (1, 0), (0, 2), (1, 2), (2, 0), (2, 2), (3, 0))
LEAF_KINDS = D.LEAF_KINDS + ('GF-root',)
GF_BOUND_NAMES = ('gf_rungs', 'gf_states', 'gf_trans', 'gf_configs')
BOUND_NAMES = tuple(x for x in D.BOUND_NAMES if x != 'max_round') + GF_BOUND_NAMES + ('max_round',)


class Bounds(NamedTuple):
    # Stage 449's DESC bounds (same names, order and defaults as stage449_desc.Bounds) ...
    max_depth: int = 12
    head_steps: int = 3000
    max_term: int = 5000
    max_states: int = 4000
    max_trans: int = 40000
    max_configs: int = 1_000_000
    max_nodes: int = 40
    split_max: int = 64
    # ... and GF's: rungs of the ladder, caps per GF completion
    gf_rungs: int = 8
    gf_max_states: int = 20000
    gf_max_trans: int = 800_000
    gf_max_configs: int = 4_000_000


assert Bounds._fields[:len(D.Bounds._fields)] == D.Bounds._fields
assert tuple(Bounds())[:len(D.Bounds._fields)] == tuple(D.Bounds())


class GFResult(NamedTuple):
    verdict: str                 # 'separated' | 'undecided'
    bounds_hit: tuple
    cert: object                 # stage447_sep.Cert or None
    stats: dict


def ladder(n):
    """the first n rungs (h, K): O17's eight, then h + K = 3, 4, ... with K ascending"""
    out = list(O17_LADDER[:n])
    s = 3
    while len(out) < n:
        for K in range(s + 1):
            hk = (s - K, K)
            if hk not in O17_LADDER and len(out) < n:
                out.append(hk)
        s += 1
    return tuple(out)


# --- the watch rule ---------------------------------------------------------------------------------------------------
def _branch(t, u, out):
    if t == u or t == P.S or u == P.S:
        return
    d0, d1 = t[0] != u[0], t[1] != u[1]
    sv = any((x == P.S) != (y == P.S) for x, y in ((t[0], u[0]), (t[1], u[1])))
    if P.is_nf(t) and P.is_nf(u) and ((d0 and d1) or sv):
        out.append((t, u))
    _branch(t[0], u[0], out)
    _branch(t[1], u[1], out)


def watch(t, u):
    """O17's generic watch set W for (t, u) (a tuple, largest first)"""
    fr = []
    _branch(t, u, fr)
    W = []
    for a, b in fr:
        for v in (a, b):
            if v != P.S and v not in W:
                W.append(v)
    if not W:
        W = P._ordered_nfs(P.subterms(t, set()) ^ P.subterms(u, set()))[:6]
    return tuple(sorted(W, key=lambda v: (-P.size(v), P.show(v)))[:WATCH_CAP])


_generic_watch = watch                  # module-level names for gf_separate, whose parameters shadow them
_rungs = ladder


# --- the GF completion ------------------------------------------------------------------------------------------------
def gf_complete(t1, t2, h, K, W, bounds):
    """GF(h, K, W) on (t1, t2): (completion, sv, q_t1, q_t2); raises stage447_sep.Cap at the bounds' GF caps"""
    E = set()
    for w in W:
        P.subterms(w, E)
    ab = P._Abs(K, E, W)
    C = P._Completion(bounds.gf_max_states, bounds.gf_max_trans, bounds.gf_max_configs, math.inf)
    sv = C.sid((('i', P.S), ab.leaf()))
    memo = {}

    def val(t):
        if t == P.S:
            return sv
        r = memo.get(t)
        if r is None:
            p, q = val(t[0]), val(t[1])
            r = memo[t] = C.sid((('i', t), ab.app(C.V[p][1], C.V[q][1])))
            C.add(p, q, r)
        return r
    q1, q2 = val(t1), val(t2)

    def name(q, s, av):
        g = C.V[q][0]
        if g[0] == 'i':
            return C.sid((('n', q, s), av))
        return C.sid((('n', g[1], (g[2] + s)[-h:] if h > 0 else ''), av))

    def fix(qx, qy, qz, q):
        n1 = name(q, 'L', ab.app(C.V[qx][1], C.V[qz][1]))
        n2 = name(q, 'R', ab.app(C.V[qy][1], C.V[qz][1]))
        C.add(qx, qz, n1)
        C.add(qy, qz, n2)
        C.add(n1, n2, q)
    C.run(sv, fix)
    return C, sv, q1, q2


def _cap_reason(msg, bounds):
    # Caps are checked with `>` on every limit, so the first exceeded limit is the reason; the final fallback
    # (gf_configs) is reached only when the configuration count is the one exceeded.
    if msg == 'time':
        raise AssertionError('GF hit a wall-clock cap although tmax = inf')
    _, st, _, tr, _, cf = msg.split()
    if int(st) > bounds.gf_max_states:
        return 'gf_states'
    if int(tr) > bounds.gf_max_trans:
        return 'gf_trans'
    return 'gf_configs'


def gf_separate(t, u, watch=None, bounds=None, ladder=None):
    """the GF ladder on (t, u) itself (no reduction steps): the first separating rung, its certificate re-checked by
    stage447_sep.check; watch None = the generic watch rule, () = no watched NFs"""
    b = bounds or Bounds()
    W = _generic_watch(t, u) if watch is None else tuple(watch)
    rungs = _rungs(b.gf_rungs) if ladder is None else tuple(ladder)
    stats = {'watch': [P.show(w) for w in W], 'tries': []}
    hit = set()
    if t == u:
        return GFResult('undecided', (), None, stats)
    for (h, K) in rungs:
        try:
            C, sv, q1, q2 = gf_complete(t, u, h, K, W, b)
        except P.Cap as e:
            why = _cap_reason(str(e), b)
            hit.add(why)
            stats['tries'].append(['GF%d.%d' % (h, K), why])
            continue
        if q1 == q2:
            stats['tries'].append(['GF%d.%d' % (h, K), 'same-state'])
            continue
        cert = C.cert(sv, q1, q2, 'GF%d.%d' % (h, K))
        if (q1, q2) in set(cert.reach):
            stats['tries'].append(['GF%d.%d' % (h, K), 'merged', cert.nstates])
            continue
        if not P.check(cert, t, u):
            raise AssertionError('GF produced a certificate the checker rejects at GF%d.%d' % (h, K))
        stats['tries'].append(['GF%d.%d' % (h, K), 'SEP', cert.nstates])
        stats.update(h=h, K=K, states=cert.nstates, trans=len(cert.trans))
        return GFResult('separated', (), cert, stats)
    hit.add('gf_rungs')
    return GFResult('undecided', tuple(x for x in GF_BOUND_NAMES if x in hit), None, stats)


# --- DESC-GF ----------------------------------------------------------------------------------------------------------
class _GFSearch(D._Search):
    """Stage 449's descent with the leaf separator "G0, else the GF ladder" (memoised per pair; the GF bounds hit are
    re-reported on every use, since the hit set is per pass)"""

    def __init__(self, bounds):
        super().__init__(bounds)
        self.gf_memo = {}
        self.gf_runs = 0
        self.hit = set()

    def g0(self, a, b):
        c, why = super().g0(a, b)
        if c is not None:
            return c, why
        r = self.gf_memo.get((a, b))
        if r is None:
            self.gf_runs += 1
            g = gf_separate(a, b, None, self.b)
            r = self.gf_memo[(a, b)] = (g.cert, g.bounds_hit)
        if r[0] is None:
            self.hit.update(r[1])
        return r[0], why


def _sep_result(cert, t, u, c, stats):
    root = cert.root()
    if root != c or not P.check(root, t, u):
        raise AssertionError('DESC-GF certificate rejected by the independent checker at the root')
    stats.update(leaf_kind=cert.leaf['kind'], leaf_depth=cert.leaf['depth'], leaf_level=cert.leaf['level'],
                 leaf_states=cert.leaf['nstates'], states=root.nstates, trans=len(root.trans))
    return D.Result('separated', (), cert, stats)


def _passes(S, t, u, b, stats):
    """the pass loop of stage449_desc.desc_g0 (iterative deepening n = 1 .. max_depth) on the search S"""
    res = None
    for n in range(1, b.max_depth + 1):
        stats['passes'] = stats.get('passes', 0) + 1
        res = S.run_pass(t, u, n)
        if res is not None:
            break
        if not S.depth_limited and 'max_nodes' not in S.hit:
            break                                   # a deeper pass would visit exactly the same nodes
    return res


def _hit(S, b):
    hit = set(S.hit) - {'lift_rejected'}
    if S.depth_limited and S.n >= b.max_depth:
        hit.add('max_depth')
    return hit


def desc_gf(t, u, bounds=None):
    """DESC-GF on (t, u): a stage449_desc.Result; a 'separated' certificate has been re-checked on (t, u).
    Phases: 'GF-root' (GF on the original pair), 'G0' (exactly DESC-G0's search), 'GF' (the descent with GF at every
    node); stats['phase'] names the phase that decided."""
    b = bounds or Bounds()
    ts, us = P.show(t), P.show(u)
    stats = {'passes': 0, 'gf_runs': 0}
    root_hit = ()
    if t != u:
        g = gf_separate(t, u, None, b)
        stats['gf_runs'] = 1
        if g.verdict == 'separated':
            cert = D.Cert(ts, us, 'separated', (), D._leaf_record(g.cert, 'GF-root', 0), None)
            stats.update(phase='GF-root', nodes=0, g0_runs=0)
            return _sep_result(cert, t, u, g.cert, stats)
        root_hit = g.bounds_hit
    S0 = D._Search(b)                               # phase G0: DESC-G0 itself (containment of DESC-G0)
    res = _passes(S0, t, u, b, stats)
    hit = _hit(S0, b)
    stats.update(phase='G0', nodes=S0.nodes, g0_runs=S0.g0_runs)
    lift_rejected = 'lift_rejected' in S0.hit
    if res is None and t != u:
        S = _GFSearch(b)                            # phase GF: shares the pure memo tables of phase G0
        S.hnf_memo, S.g0_memo, S.split_memo = S0.hnf_memo, S0.g0_memo, S0.split_memo
        S.gf_memo[(t, u)] = (None, root_hit)
        res = _passes(S, t, u, b, stats)
        hit |= _hit(S, b) | set(root_hit)
        stats.update(phase='GF', nodes=S0.nodes + S.nodes, g0_runs=S0.g0_runs + S.g0_runs,
                     gf_runs=stats['gf_runs'] + S.gf_runs)
        lift_rejected = lift_rejected or 'lift_rejected' in S.hit
    if res is None:
        stats['lift_rejected'] = lift_rejected
        hit = tuple(x for x in BOUND_NAMES if x in hit)
        return D.Result('undecided' if hit else 'exhausted', hit, None, stats)
    if res[0] == 'eq':
        cert = D.Cert(ts, us, 'convertible', witness=(tuple(res[1]), tuple(res[2])))
        if P.replay(t, cert.witness[0]) != P.replay(u, cert.witness[1]):
            raise AssertionError('convertible witness does not replay to a common term')
        return D.Result('convertible', (), cert, stats)
    _, path, leaf, c = res
    return _sep_result(D.Cert(ts, us, 'separated', tuple(path), leaf, None), t, u, c, stats)


def bounds_for(B):
    """round B >= 1: stage449_desc.bounds_for(B) plus GF caps, every bound strictly increasing in B"""
    g = 2 ** B
    return Bounds(*D.bounds_for(B), gf_rungs=6 + 2 * B, gf_max_states=10000 * g, gf_max_trans=400_000 * g,
                  gf_max_configs=2_000_000 * g)


def desc_gf_dovetail(t, u, max_round=None):
    """the unbounded DESC-GF: desc_gf(t, u, bounds_for(B)) for B = 1, 2, ...; the first 'separated' or 'convertible'
    verdict (round in stats['round']); a finite max_round gives undecided(max_round, <last round's bounds hit>)"""
    r = D.Result('undecided', (), None, {'round': 0})
    B = 0
    while max_round is None or B < max_round:
        B += 1
        r = desc_gf(t, u, bounds_for(B))
        r.stats['round'] = B
        if r.verdict in ('separated', 'convertible'):
            return r
    hit = set(r.bounds_hit) | {'max_round'}
    return D.Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, dict(r.stats, round=B))


recheck = D.recheck
recheck_file = D.recheck_file


# --- CLI --------------------------------------------------------------------------------------------------------------
def _parse_args(args):
    kw, dovetail = {}, None
    names = {'--' + f.replace('_', '-'): f for f in Bounds._fields}
    i = 0
    while i < len(args):
        if i + 1 >= len(args) or (args[i] not in names and args[i] != '--dovetail'):
            raise SystemExit('unknown option %r (known: --dovetail %s)' % (args[i], ' '.join(sorted(names))))
        if args[i] == '--dovetail':
            dovetail = int(args[i + 1])
        else:
            kw[names[args[i]]] = int(args[i + 1])
        i += 2
    if dovetail is not None and kw:
        raise SystemExit('--dovetail uses bounds_for(B); give no other bounds')
    return Bounds(**kw), dovetail


def run(setname, start, count, outp, bounds, dovetail=None):
    rows = P.read_set(setname)[start:start + count]
    with open(outp, 'a') as f:
        for i, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = desc_gf_dovetail(t, u, dovetail) if dovetail is not None else desc_gf(t, u, bounds)
            rec = {'set': setname, 'i': start + i, 'label': lab, 'verdict': r.label(), 'stats': r.stats}
            if dovetail is None:
                rec['bounds'] = bounds._asdict()
            else:
                rec['max_round'] = dovetail
            if r.cert is not None:
                js = r.cert.to_json()
                rec['checked'] = recheck(js, t, u)
                rec['cert'] = json.loads(js)
            rec['sec'] = round(time.time() - t0, 2)        # reported only; no verdict depends on it
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()
            print(start + i, lab, r.label(), r.stats.get('leaf_kind'), r.stats.get('leaf_level'),
                  r.stats.get('states'), rec['sec'], flush=True)


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 5:
        bounds, dovetail = _parse_args(argv[5:])
        run(argv[1], int(argv[2]), int(argv[3]), argv[4], bounds, dovetail)
    elif argv and argv[0] == 'recheck' and len(argv) == 2:
        n, bad = recheck_file(argv[1])
        print('rechecked %d certificates: %d accepted, %d rejected' % (n, n - bad, bad))
        if bad:
            raise SystemExit(1)
    else:
        raise SystemExit('usage: run SET START COUNT OUT [--dovetail R | --max-depth N ...] | recheck FILE')


if __name__ == '__main__':
    main(sys.argv[1:])
