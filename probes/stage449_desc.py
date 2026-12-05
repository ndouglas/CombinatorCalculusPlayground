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
#       (k in SPLIT_STEPS) the function part E of a' = E c is itself head-divergent; the function parts are descended
#       into and a separation is lifted through the application (`lift_app`), accepted only if `check` passes at that
#       node (the lift is sound only when E really is head-divergent, which the checker decides).
#   G0 is the Stage 447 G0 completion (`stage447_sep.separate` at level G0 only) with the wall-clock cap disabled
#   (tmax = inf) and deterministic state / transition / configuration caps instead. The first separating leaf found is
#   lifted to the root and re-checked by `stage447_sep.check` on the ORIGINAL pair before `separated` is returned.
#   Verdicts: `separated` (with a certificate), `convertible` (a replayable witness: both sides reach one term),
#   `undecided` with the bounds that were hit (max_depth, max_nodes, head_steps, max_term, max_states, max_trans,
#   max_configs, split), or `exhausted` (no bound hit and nothing separated; never observed, kept for honesty).
#   No verdict depends on timing.
# * Certificates (`Cert`) are JSON: the pair, the descent path root -> leaf (per layer: 'hnf' with arity, component,
#   head steps; or 'app' with the split's head steps) and the leaf automaton (TreeAut format: sv, trans, reach, q1,
#   q2, steps). `recheck(json, t, u)` rebuilds the root automaton by re-applying the lifts and calls the independent
#   `stage447_sep.check`; a convertible witness is re-checked by replaying both step lists.
# * CLI:  run SET START COUNT OUT [--max-depth N --head-steps N --max-term N --max-states N --max-trans N
#                                  --max-configs N --max-nodes N]     (SET: a stage447_sep set name or a path)
#         recheck FILE                                                (JSONL records with 'cert', or one JSON cert)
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
SPLIT_STEPS = (0, 4, 16, 64)
LEAF_KINDS = ('L1', 'L2', 'L3-hnf', 'L3-div')
BOUND_NAMES = ('max_depth', 'max_nodes', 'head_steps', 'max_term', 'max_states', 'max_trans', 'max_configs', 'split')


class Bounds(NamedTuple):
    max_depth: int = 12          # INF-prefix descent depth (iterative deepening n = 1 .. max_depth)
    head_steps: int = 3000       # head steps per head normalisation
    max_term: int = 5000         # term size (nodes) during head normalisation
    max_states: int = 4000       # G0 states
    max_trans: int = 40000       # G0 transitions
    max_configs: int = 1_000_000 # G0 S-configurations examined
    max_nodes: int = 40          # descent nodes per pass


class Result(NamedTuple):
    verdict: str                 # 'separated' | 'convertible' | 'undecided' | 'exhausted'
    bounds_hit: tuple            # sorted bound names (meaningful for 'undecided')
    cert: object                 # Cert or None
    stats: dict

    def label(self):
        if self.verdict == 'undecided':
            return 'undecided(%s)' % ','.join(self.bounds_hit)
        return self.verdict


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
        for e in reversed(self.path):
            if e['op'] == 'hnf':
                if e['arity'] not in (1, 2) or e['comp'] not in range(e['arity']):
                    raise ValueError('bad hnf layer')
                c = P.lift(c, e['arity'], e['comp'], e['steps_t'], e['steps_u'])
            elif e['op'] == 'app':
                c = lift_app(c, e['steps_t'], e['steps_u'])
            else:
                raise ValueError('bad layer %r' % e['op'])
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
            for k in SPLIT_STEPS:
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
        self.found = None                 # (path, leaf record, root P.Cert)
        res = self.go(t, u, 0)
        return res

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
        if a2[0] == b2[0]:
            return None                     # only the arguments differ: N16 descends function parts only
        r = self.go(a2[0], b2[0], depth + 1)
        if r is None:
            return None
        if r[0] == 'eq':
            if a2[1] == b2[1]:
                return ('eq', tuple(s1) + tuple('L' + p for p in r[1]), tuple(s2) + tuple('L' + p for p in r[2]))
            return None
        c = lift_app(r[3], s1, s2)
        if not P.check(c, a, b):
            self.hit.add('lift_rejected')
            return None
        layer = {'op': 'app', 'steps_t': list(s1), 'steps_u': list(s2)}
        return ('sep', [layer] + r[1], r[2], c)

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
    except (ValueError, KeyError, TypeError, IndexError, AttributeError):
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
    for o in objs:
        c = o.get('cert', o if 'format' in o else None)
        if c is None:
            continue
        if recheck(json.dumps(c), c['t'], c['u']):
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
