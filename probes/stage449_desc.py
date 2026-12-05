# Stage 449: DESC-G0, the canonical separator for CL(S) (C36), as a deterministic procedure.
#
# Promotes N16's prototype (probes/prototypes/stage448/sep3.py / sep3n.py, docs/rta97-n16-recon-2026-12-05.md §3) to a
# committed, tested probe with no wall-clock caps and bound-explicit verdicts:
#
# * `desc_g0(t, u, bounds)`: iterative deepening over the INF-prefix depth n = 1, 2, ..., bounds.max_depth. One pass at
#   depth n is a pre-order descent from the root pair; at every node (a, b):
#     - a == b: the node is closed (convertible, empty witness);
#     - head-normalise both sides (head steps only, <= bounds.head_steps steps, terms <= bounds.max_term nodes);
#     - both hnf, different arity: leaf L1 (stage447_sep.shape_cert);
#     - both hnf, identical: closed (convertible, the head steps are the witness);
#     - both hnf, same arity: G0 on the two hnfs (leaf L3-hnf); then, if depth < n, the differing components in index
#       order, a component separation lifted through the hnf layer by stage447_sep.lift;
#     - one hnf, one head-divergent (within the caps): G0 on (a, b) (leaf L2); no descent;
#     - both head-divergent: G0 on (a, b) (leaf L3-div); then, if depth < n, the top split (N16): after k head steps
#       (k = 0, 4, 16, ... <= bounds.split_max) the function part E of a' = E c is itself judged head-divergent; with
#       b' = F d likewise, E c ~ F d iff E ~ F and c ~ d (Lean: joinable_app_iff_of_noHnf), so the descent visits the
#       function pair (comp 0), then the argument pair (comp 1). A function separation is lifted by `lift_app`, an
#       argument separation by `lift_arg` (the G0 automaton of (E, F) beside the argument automaton); either lift is
#       accepted only if `check` passes at that node. Soundness never relies on head-divergence (every certificate is
#       re-checked); head-divergence is only why this descent is complete.
#   G0 is the Stage 447 G0 completion (`stage447_sep.separate` at level G0 only) with the wall-clock cap disabled
#   (tmax = inf) and deterministic state / transition / configuration caps instead. The first separating leaf found is
#   lifted to the root and re-checked by `stage447_sep.check` on the ORIGINAL pair before `separated` is returned.
#   Verdicts: `separated` (with a certificate), `convertible` (a replayable witness: both sides reach one term),
#   `undecided` with the bounds that were hit (max_depth, max_nodes, head_steps, max_term, max_states, max_trans,
#   max_configs, split; max_round for the dovetail), or `exhausted` (no bound hit and nothing separated; never
#   observed, kept for honesty).
#   No verdict depends on timing.
# * `desc_g0_dovetail(t, u, max_round=None)`: the UNBOUNDED procedure. For B = 1, 2, ... it runs
#   desc_g0(t, u, bounds_for(B)), every bound (depth, head steps, term size, G0 states / transitions / configurations,
#   nodes, split steps) strictly increasing in B by a fixed schedule, and returns the first `separated` or `convertible`
#   verdict. desc_g0 need not be monotone in B (larger caps can change which node is reached first, or let a
#   head-divergence judgement flip); this is harmless for the dovetailed form, which only asks for SOME round to decide.
#   Conjecture C36 (DESC-G0) := for every non-convertible pair (t, u), desc_g0_dovetail(t, u) halts with `separated`;
#   equivalently, there is a B with desc_g0(t, u, bounds_for(B)) = separated. On convertible pairs it can only return
#   `convertible` (separations are checked) and does so iff some round finds a common reduct by its replayed witness.
# * Certificates (`Cert`) are JSON: the pair, the descent path root -> leaf (per layer: 'hnf' with arity, component,
#   head steps; or 'app' with component 0/1 and the split's head steps) and the leaf automaton (TreeAut format: sv,
#   trans, reach, q1, q2, steps). `recheck(json, t, u)` rebuilds the root automaton by re-applying the lifts and
#   calls the independent `stage447_sep.check`; a convertible witness is re-checked by replaying both step lists.
# * CLI:  run SET START COUNT OUT [--max-depth N --head-steps N --max-term N --max-states N --max-trans N
#                                  --max-configs N --max-nodes N --split-max N]
#                                  (SET: a stage447_sep set name or a path)
#         recheck FILE             (JSONL records with 'cert', bound to their input-set row; or one JSON certificate)
#
# Memory: single process; per call the memo tables hold only the nodes of the descent (<= max_nodes per pass); run
# chunks under memguard.sh 3000 timeout 900.
import json
import math
import sys
import time
from typing import NamedTuple

import stage447_sep as P

FORMAT = 'stage449-desc-g0/1'
LEAF_KINDS = ('L1', 'L2', 'L3-hnf', 'L3-div')
BOUND_NAMES = ('max_depth', 'max_nodes', 'head_steps', 'max_term', 'max_states', 'max_trans', 'max_configs', 'split',
               'max_round')


class Bounds(NamedTuple):
    max_depth: int = 12          # INF-prefix descent depth (iterative deepening n = 1 .. max_depth)
    head_steps: int = 3000       # head steps per head normalisation
    max_term: int = 5000         # term size (nodes) during head normalisation
    max_states: int = 4000       # G0 states
    max_trans: int = 40000       # G0 transitions
    max_configs: int = 1_000_000 # G0 S-configurations examined
    max_nodes: int = 40          # descent nodes per pass
    split_max: int = 64          # largest head-step count k tried by a top split (k = 0, 4, 16, ... <= split_max)


class Result(NamedTuple):
    verdict: str                 # 'separated' | 'convertible' | 'undecided' | 'exhausted'
    bounds_hit: tuple            # sorted bound names (meaningful for 'undecided')
    cert: object                 # Cert or None
    stats: dict

    def label(self):
        if self.verdict == 'undecided':
            return 'undecided(%s)' % ','.join(self.bounds_hit)
        return self.verdict


def _split_schedule(kmax):
    ks, k = [0], 4
    while k <= kmax:
        ks.append(k)
        k *= 4
    return ks


def _hnf_prefix(arity, comp):
    return 'R' if arity == 1 or comp == 1 else 'LR'


class Cert(NamedTuple):
    t: str
    u: str
    verdict: str                 # 'separated' | 'convertible'
    path: tuple = ()             # root -> leaf: {'op': 'hnf', 'arity', 'comp', 'steps_t', 'steps_u'}
                                 #               | {'op': 'app', 'steps_t', 'steps_u'}
    leaf: dict = None            # {'kind', 'depth', 'level', 'sv', 'trans', 'reach', 'q1', 'q2', 'nstates',
                                 #  'steps_t', 'steps_u'}; reach is used only when path is empty (lifts recompute it)
    witness: tuple = None        # convertible: (steps_t, steps_u) with replay(t) == replay(u)

    def to_json(self):
        obj = {'format': FORMAT, 't': self.t, 'u': self.u, 'verdict': self.verdict}
        if self.verdict == 'separated':
            obj['path'] = [dict(e) for e in self.path]
            obj['leaf'] = self.leaf
        else:
            obj['witness'] = [list(self.witness[0]), list(self.witness[1])]
        return json.dumps(obj, sort_keys=True, separators=(',', ':'))

    @staticmethod
    def from_json(s):
        obj = json.loads(s) if isinstance(s, str) else s
        if obj.get('format') != FORMAT:
            raise ValueError('not a %s certificate' % FORMAT)
        if obj['verdict'] == 'separated':
            return Cert(obj['t'], obj['u'], 'separated', tuple(obj['path']), obj['leaf'], None)
        if obj['verdict'] == 'convertible':
            w = obj['witness']
            return Cert(obj['t'], obj['u'], 'convertible', (), None, (tuple(w[0]), tuple(w[1])))
        raise ValueError('unknown verdict %r' % obj['verdict'])

    def root(self):
        """the stage447_sep.Cert for (t, u): the leaf automaton lifted through the recorded layers"""
        lf = self.leaf
        c = P.Cert(int(lf['sv']), tuple(tuple(int(x) for x in tr) for tr in lf['trans']),
                   tuple(tuple(int(x) for x in p) for p in lf['reach']), int(lf['q1']), int(lf['q2']),
                   tuple(lf['steps_t']), tuple(lf['steps_u']), lf['level'], int(lf['nstates']))
        nodes = []                                   # (a', b') after each layer's head steps, root -> leaf
        a, b = P.parse(self.t), P.parse(self.u)
        for e in self.path:
            a, b = P.replay(a, e['steps_t']), P.replay(b, e['steps_u'])
            nodes.append((a, b))
            comp = e['comp']
            if e['op'] == 'hnf':
                if e['arity'] not in (1, 2) or comp not in range(e['arity']):
                    raise ValueError('bad hnf layer')
                ka, kb = P.spine(a), P.spine(b)
                if ka[0] != P.S or kb[0] != P.S or len(ka[1]) != e['arity'] or len(kb[1]) != e['arity']:
                    raise ValueError('hnf layer does not match the terms')
                a, b = ka[1][comp], kb[1][comp]
            elif e['op'] == 'app':
                if comp not in (0, 1) or a == P.S or b == P.S:
                    raise ValueError('bad app layer')
                a, b = a[comp], b[comp]
            else:
                raise ValueError('bad layer %r' % e['op'])
        for e, (a, b) in zip(reversed(self.path), reversed(nodes)):
            if e['op'] == 'hnf':
                c = P.lift(c, e['arity'], e['comp'], e['steps_t'], e['steps_u'])
            elif e['comp'] == 0:
                c = lift_app(c, e['steps_t'], e['steps_u'])
            else:
                c = lift_arg(c, a[0], b[0], e['steps_t'], e['steps_u'])
        return c


def _leaf_record(c, kind, depth):
    return {'kind': kind, 'depth': depth, 'level': c.level, 'sv': c.sv, 'trans': [list(x) for x in c.trans],
            'reach': [list(x) for x in c.reach], 'q1': c.q1, 'q2': c.q2, 'nstates': c.nstates,
            'steps_t': list(c.steps_t), 'steps_u': list(c.steps_u)}


def lift_app(cert, steps_t, steps_u):
    """a separation of function parts E, E' (at L after the recorded head steps) lifted through one application with an
    arbitrary argument (N16 sep3.py); sound only when E, E' are head-divergent -- `check` decides validity"""
    sv, n = cert.sv, cert.nstates
    trans, U, n = P._with_universal(list(cert.trans), sv, n)
    Q1, Q2 = n, n + 1
    n += 2
    trans += [(cert.q1, sv, Q1), (cert.q1, U, Q1), (cert.q2, sv, Q2), (cert.q2, U, Q2)]
    C = P._Completion(10**9, 10**9, 10**9, math.inf)
    for (a, b, r) in trans:
        C.add(a, b, r)
    return P.Cert(sv, tuple(sorted(set(trans))), tuple(sorted(C.common_pairs(sv))), Q1, Q2,
                  tuple(steps_t) + tuple('L' + p for p in cert.steps_t),
                  tuple(steps_u) + tuple('L' + p for p in cert.steps_u), cert.level + '^app', n)


def lift_arg(cert, E, F, steps_t, steps_u, budget=None):
    """a separation of the arguments c, d (at R after the recorded head steps) of E c, F d lifted through the
    application: the G0 automaton of (E, F) (states for E, F closed under S-rewriting) next to the argument
    automaton, with (qE, q1) -> Q1 and (qF, q2) -> Q2. Sound when E, F are head-divergent and G0's over-approximation
    of their reducts has no S x y form -- `check` decides validity. `budget` caps the G0 completion (P.Cap); None =
    uncapped (G0 is total)."""
    bud = budget or P.Budget(g_maxst=10**9, maxtr=10**9, maxcf=10**12, tmax=math.inf)
    C, sv, qE, qF = P._g_complete(E, F, 0, bud)
    n0 = len(C.V)

    def m(s):
        return sv if s == cert.sv else n0 + s
    trans = [(a, b, r) for (a, b), rs in C.D.items() for r in rs]
    trans += [(m(a), m(b), m(r)) for (a, b, r) in cert.trans]
    n = n0 + cert.nstates
    Q1, Q2 = n, n + 1
    n += 2
    trans += [(qE, m(cert.q1), Q1), (qF, m(cert.q2), Q2)]
    C2 = P._Completion(10**9, 10**9, 10**9, math.inf)
    for (a, b, r) in trans:
        C2.add(a, b, r)
    return P.Cert(sv, tuple(sorted(set(trans))), tuple(sorted(C2.common_pairs(sv))), Q1, Q2,
                  tuple(steps_t) + tuple('R' + p for p in cert.steps_t),
                  tuple(steps_u) + tuple('R' + p for p in cert.steps_u), cert.level + '^arg', n)


class _Search:
    """one desc_g0 call: memo tables shared by the passes (keyed by terms; every entry is a pure function of its key
    and the bounds, so memoisation does not change any result)"""

    def __init__(self, bounds):
        self.b = bounds
        self.bud = P.Budget(g_maxst=bounds.max_states, maxtr=bounds.max_trans, maxcf=bounds.max_configs,
                            tmax=math.inf)
        self.hnf_memo = {}
        self.g0_memo = {}
        self.split_memo = {}
        self.g0_runs = 0

    # -- bounded primitives, each returning the bound it hit (or None) --
    def hnf(self, a):
        r = self.hnf_memo.get(a)
        if r is None:
            h, st = P.head_normalise(a, self.b.head_steps, self.b.max_term)
            why = None if h is not None else ('head_steps' if len(st) >= self.b.head_steps else 'max_term')
            r = self.hnf_memo[a] = (h, tuple(st), why)
        return r

    def g0(self, a, b):
        key = (a, b)
        r = self.g0_memo.get(key)
        if r is None:
            log = []
            self.g0_runs += 1
            c = P.separate(a, b, self.bud, g_levels=(0,), v_levels=(), log=log)
            why = None
            for entry in log:
                if entry[1].startswith('cap: '):
                    why = self._cap_reason(entry[1][5:])
            r = self.g0_memo[key] = (c, why)
        return r

    def _cap_reason(self, msg):
        if msg == 'time':
            raise AssertionError('G0 hit a wall-clock cap although tmax = inf')
        _, st, _, tr, _, cf = msg.split()
        if int(st) > self.b.max_states:
            return 'max_states'
        if int(tr) > self.b.max_trans:
            return 'max_trans'
        return 'max_configs'

    def split(self, a):
        """the top split of a head-divergent a: (a', steps) with a' = E c, E judged head-divergent, or (None, why)"""
        r = self.split_memo.get(a)
        if r is None:
            r = None
            for k in _split_schedule(self.b.split_max):
                a2, st = a, []
                for _ in range(k):
                    _, args = P.spine(a2)
                    if len(args) < 3 or P.size(a2) > self.b.max_term:
                        break
                    p = 'L' * (len(args) - 3)
                    a2 = P.step_at(a2, p)
                    st.append(p)
                if a2 == P.S:
                    break
                if self.hnf(a2[0])[0] is None:
                    r = (a2, tuple(st))
                    break
            if r is None:
                r = (None, 'split')
            self.split_memo[a] = r
        return r

    # -- one pass at depth n --
    def run_pass(self, t, u, n):
        self.n = n
        self.nodes = 0
        self.hit = set()
        self.depth_limited = False
        return self.go(t, u, 0)

    def go(self, a, b, depth):
        """('sep', path, leaf, cert) | ('eq', steps_a, steps_b) | None; cert is the node-level P.Cert"""
        if a == b:
            return ('eq', (), ())
        if self.nodes >= self.b.max_nodes:
            self.hit.add('max_nodes')
            return None
        self.nodes += 1
        ha, sa, wa = self.hnf(a)
        hb, sb, wb = self.hnf(b)
        if ha is not None and hb is not None:
            aa, ab = P.spine(ha)[1], P.spine(hb)[1]
            if len(aa) != len(ab):
                c = P.shape_cert(len(aa), len(ab), sa, sb)
                return ('sep', [], _leaf_record(c, 'L1', depth), c)
            if ha == hb:
                return ('eq', sa, sb)
            c = self.leaf_g0(ha, hb, sa, sb)
            if c is not None:
                return ('sep', [], _leaf_record(c, 'L3-hnf', depth), c)
            if depth >= self.n:
                self.depth_limited = True
                return None
            arity = len(aa)
            wit_a, wit_b, closed = list(sa), list(sb), True
            for i, (x, y) in enumerate(zip(aa, ab)):
                if x == y:
                    continue
                r = self.go(x, y, depth + 1)
                if r is None:
                    closed = False
                    continue
                pre = _hnf_prefix(arity, i)
                if r[0] == 'sep':
                    # internal invariant: the hnf lift is sound on paper; it is checked only at the root
                    # (desc_g0's final assertion), where a failure raises instead of yielding a verdict.
                    c = P.lift(r[3], arity, i, sa, sb)
                    layer = {'op': 'hnf', 'arity': arity, 'comp': i, 'steps_t': list(sa), 'steps_u': list(sb)}
                    return ('sep', [layer] + r[1], r[2], c)
                wit_a += [pre + p for p in r[1]]
                wit_b += [pre + p for p in r[2]]
            return ('eq', tuple(wit_a), tuple(wit_b)) if closed else None
        for w in (wa, wb):
            if w is not None:
                self.hit.add(w)
        if (ha is None) != (hb is None):
            c = self.leaf_g0(a, b, (), ())
            return ('sep', [], _leaf_record(c, 'L2', depth), c) if c is not None else None
        # both head-divergent (within the caps)
        c = self.leaf_g0(a, b, (), ())
        if c is not None:
            return ('sep', [], _leaf_record(c, 'L3-div', depth), c)
        if depth >= self.n:
            self.depth_limited = True
            return None
        a2, s1 = self.split(a)
        b2, s2 = self.split(b)
        if a2 is None or b2 is None:
            self.hit.add('split')
            return None
        if a2 == b2:
            return ('eq', s1, s2)
        # a2 = E c, b2 = F d with E, F head-divergent: E c ~ F d iff E ~ F and c ~ d (joinable_app_iff_of_noHnf), so
        # descend into the function pair (comp 0), then the argument pair (comp 1)
        wit_a, wit_b, closed = list(s1), list(s2), True
        for comp, pre in ((0, 'L'), (1, 'R')):
            x, y = a2[comp], b2[comp]
            if x == y:
                continue
            r = self.go(x, y, depth + 1)
            if r is None:
                closed = False
                continue
            if r[0] == 'eq':
                wit_a += [pre + p for p in r[1]]
                wit_b += [pre + p for p in r[2]]
                continue
            if comp == 0:
                c = lift_app(r[3], s1, s2)
            else:
                c = self.lift_arg(r[3], a2[0], b2[0], s1, s2)
            if c is None or not P.check(c, a, b):
                self.hit.add('lift_rejected')
                closed = False
                continue
            layer = {'op': 'app', 'comp': comp, 'steps_t': list(s1), 'steps_u': list(s2)}
            return ('sep', [layer] + r[1], r[2], c)
        return ('eq', tuple(wit_a), tuple(wit_b)) if closed else None

    def lift_arg(self, cert, E, F, steps_t, steps_u):
        try:
            return lift_arg(cert, E, F, steps_t, steps_u, self.bud)
        except P.Cap as e:
            self.hit.add(self._cap_reason(str(e)))
            return None

    def leaf_g0(self, a, b, sa, sb):
        c, why = self.g0(a, b)
        if why is not None:
            self.hit.add(why)
        if c is None:
            return None
        return c._replace(steps_t=tuple(sa) + c.steps_t, steps_u=tuple(sb) + c.steps_u)


def desc_g0(t, u, bounds=None):
    """DESC-G0 on (t, u): a Result; a 'separated' certificate has been re-checked on (t, u) by stage447_sep.check"""
    b = bounds or Bounds()
    S = _Search(b)
    ts, us = P.show(t), P.show(u)
    stats = {'passes': 0}
    res = None
    for n in range(1, b.max_depth + 1):
        stats['passes'] = n
        res = S.run_pass(t, u, n)
        if res is not None:
            break
        if not S.depth_limited and 'max_nodes' not in S.hit:
            break                                   # a deeper pass would visit exactly the same nodes
    stats.update(nodes=S.nodes, g0_runs=S.g0_runs)
    if res is None:
        hit = set(S.hit) - {'lift_rejected'}
        if S.depth_limited and S.n >= b.max_depth:
            hit.add('max_depth')
        stats['lift_rejected'] = 'lift_rejected' in S.hit
        hit = tuple(x for x in BOUND_NAMES if x in hit)
        return Result('undecided' if hit else 'exhausted', hit, None, stats)
    if res[0] == 'eq':
        cert = Cert(ts, us, 'convertible', witness=(tuple(res[1]), tuple(res[2])))
        if P.replay(t, cert.witness[0]) != P.replay(u, cert.witness[1]):
            raise AssertionError('convertible witness does not replay to a common term')
        return Result('convertible', (), cert, stats)
    _, path, leaf, c = res
    cert = Cert(ts, us, 'separated', tuple(path), leaf, None)
    root = cert.root()
    if root != c or not P.check(root, t, u):
        raise AssertionError('DESC-G0 certificate rejected by the independent checker at the root')
    stats.update(leaf_kind=leaf['kind'], leaf_depth=leaf['depth'], leaf_states=leaf['nstates'],
                 states=root.nstates, trans=len(root.trans))
    return Result('separated', (), cert, stats)


def bounds_for(B):
    """round B >= 1 of the dovetailed procedure: every bound strictly increasing in B (B = 1 is roughly N16's caps)"""
    g = 2 ** B
    return Bounds(max_depth=4 * B, head_steps=1500 * g, max_term=2500 * g, max_states=2000 * g,
                  max_trans=20000 * g, max_configs=500_000 * g, max_nodes=20 * g, split_max=4 ** (B + 2))


def desc_g0_dovetail(t, u, max_round=None):
    """the unbounded DESC-G0: desc_g0(t, u, bounds_for(B)) for B = 1, 2, ...; the first 'separated' or 'convertible'
    verdict is returned (its round in stats['round']). With max_round = None this halts iff some round decides; a
    finite max_round turns the remaining search into undecided(max_round, <bounds of the last round>)."""
    r = Result('undecided', (), None, {'round': 0})
    B = 0
    while max_round is None or B < max_round:
        B += 1
        r = desc_g0(t, u, bounds_for(B))
        r.stats['round'] = B
        if r.verdict in ('separated', 'convertible'):
            return r
    hit = set(r.bounds_hit) | {'max_round'}
    return Result('undecided', tuple(x for x in BOUND_NAMES if x in hit), None, dict(r.stats, round=B))


def recheck(cert_json, t, u):
    """rebuild the certificate for (t, u) from its JSON and re-check it independently; False on any defect"""
    try:
        cert = Cert.from_json(cert_json)
        if isinstance(t, str):
            t = P.parse(t)
        if isinstance(u, str):
            u = P.parse(u)
        if cert.t != P.show(t) or cert.u != P.show(u):
            return False
        if cert.verdict == 'convertible':
            return P.replay(t, cert.witness[0]) == P.replay(u, cert.witness[1])
        return P.check(cert.root(), t, u)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, RecursionError):
        return False


def recheck_file(path):
    """(rechecked, failed) over a JSONL file of records with 'cert' (or a single JSON certificate)"""
    text = open(path).read()
    objs = []
    try:
        one = json.loads(text)
        objs = [one]
    except ValueError:
        objs = [json.loads(line) for line in text.splitlines() if line.strip()]
    ok = bad = 0
    rows = {}
    for o in objs:
        c = o.get('cert', o if 'format' in o else None)
        if c is None:
            continue
        t, u = c['t'], c['u']
        if 'set' in o and 'i' in o:                  # bind the certificate to its input row
            if o['set'] not in rows:
                try:
                    rows[o['set']] = P.read_set(o['set'])
                except OSError:
                    rows[o['set']] = []
            rs = rows[o['set']]
            if not 0 <= o['i'] < len(rs):
                bad += 1
                continue
            t, u = rs[o['i']][0], rs[o['i']][1]
        if recheck(json.dumps(c), t, u):
            ok += 1
        else:
            bad += 1
    return ok + bad, bad


# --- CLI --------------------------------------------------------------------------------------------------------------
def _parse_bounds(args):
    kw = {}
    names = {'--' + f.replace('_', '-'): f for f in Bounds._fields}
    i = 0
    while i < len(args):
        if args[i] not in names or i + 1 >= len(args):
            raise SystemExit('unknown bound option %r (known: %s)' % (args[i], ' '.join(sorted(names))))
        kw[names[args[i]]] = int(args[i + 1])
        i += 2
    return Bounds(**kw)


def run(setname, start, count, outp, bounds):
    rows = P.read_set(setname)[start:start + count]
    with open(outp, 'a') as f:
        for i, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = desc_g0(t, u, bounds)
            rec = {'set': setname, 'i': start + i, 'label': lab, 'verdict': r.label(), 'stats': r.stats,
                   'bounds': bounds._asdict()}
            if r.cert is not None:
                js = r.cert.to_json()
                rec['checked'] = recheck(js, t, u)
                rec['cert'] = json.loads(js)
            rec['sec'] = round(time.time() - t0, 2)        # reported only; no verdict depends on it
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()
            print(start + i, lab, r.label(), r.stats.get('leaf_kind'), r.stats.get('states'), rec['sec'],
              flush=True)


def main(argv):
    if argv and argv[0] == 'run' and len(argv) >= 5:
        run(argv[1], int(argv[2]), int(argv[3]), argv[4], _parse_bounds(argv[5:]))
    elif argv and argv[0] == 'recheck' and len(argv) == 2:
        n, bad = recheck_file(argv[1])
        print('rechecked %d certificates: %d accepted, %d rejected' % (n, n - bad, bad))
        if bad:
            raise SystemExit(1)
    else:
        raise SystemExit('usage: run SET START COUNT OUT [--max-depth N ...] | recheck FILE')


if __name__ == '__main__':
    main(sys.argv[1:])
