# Stage 451: a sound joiner, DESC-GF's convertible half.
#
# Promotes P18's scratch (probes/prototypes/stage451/join.py, witness_all.py, twinlib.py, genlib.py;
# docs/rta97-p18-recon-2026-12-05.md (1d)) to a committed, tested, deterministic, bound-explicit probe.
#
# * `join(t, u, bounds=None) -> Witness | None`: a lockstep search for a common reduct of t and u (stage447_sep
#   tuple terms). It returns a Witness (steps_t, steps_u) ONLY after `stage447_sep.replay` has turned both step lists
#   into one and the same term on the ORIGINAL pair (`check`); otherwise None. No verdict depends on time.
#   The search (one attempt per mode in bounds.rules, in order; the first replayed witness wins):
#     - equal terms join with the empty witness;
#     - both sides have a leftmost-outermost normal form within (nf_steps, nf_size): join iff the normal forms are
#       equal (both LO step lists are the witness);
#     - both sides have an hnf within (hnf_steps, hnf_size): the spines must have equal length; recurse into the
#       arguments pairwise (depth - 1), the head steps plus the prefixed argument witnesses are the witness;
#     - neither side has an hnf (within caps): head-offset alignment -- the i-th head reduct of t and the j-th of u
#       with i + j <= offset and equal spine lengths, arguments joined pairwise (depth - 1);
#     - one hnf, the other not (within caps): no decision (None).
#   Modes:
#     'plain'   exactly the above;
#     'generic' first rewrite every application f a with f a small normal form (size <= rule_size) such that f V, V an
#               opaque variable, has a leftmost-outermost normal form n(V) within (rule_steps, rule_term) to n(a),
#               bottom-up, by the SAME redex paths (valid for every a: the recorded redexes never inspect V); also after
#               every head step of the alignment;
#     'twin'    the same, with the rule restricted to f in {tau1, tau2} (Twins.lean twin1_app / twin2_app, generic
#               in a): tau_i a -> twinN(a).
#               A bottom-up rewrite stops the mode (reason 'rule_cap') past rule_total steps or hnf_size leaves: the
#               rule duplicates its argument, so nested applications can grow exponentially.
#   Every rule application is expanded into genuine S-contractions, so replay alone justifies the verdict.
#   Bounds: depth (recursion depth), offset (i + j), nf_*, hnf_*, max_calls (join nodes per search; the witness
#   extraction gets its own max_calls), rule_* (rule_total: steps of one rewrite); `bounds_for(B)` scales every
#   numeric bound with B (B = 1 = Bounds() = P18's settings plus rule_total).
# * `check(t, u, w)`: the independent check (binding to (t, u) by show, then replay); False on any defect.
# * `desc_gf_join_dovetail(t, u, max_round=None)`: per round B = 1, 2, ...: the joiner at bounds_for(B) (a replayed
#   witness -> `convertible`, stats phase 'JOIN', certificate in stage449_desc.Cert format so stage449_desc.recheck
#   re-checks it), else stage450_gf.desc_gf(t, u, stage450_gf.bounds_for(B)). `separated` behaviour is unchanged: a
#   pair the joiner joins is convertible, so no checked certificate can separate it (Church-Rosser); on every other
#   pair round B returns exactly desc_gf's verdict.
# * CLI:
#     census SET OUT [--start N --count N]   the joiner at bounds_for(1) on every row: JSONL {set, i, label,
#                                             joined, rule, n_t, n_u, common_size, witness (compact JSON)}
#     dovetail SET OUT R [--start N --count N] desc_gf_join_dovetail(t, u, R) on every row: JSONL {set, i, label,
#                                             verdict, round, phase, join, checked}
#     compact OUT_GZ NAME=JSONL...            census records without witnesses, set renamed NAME (gzip, mtime 0)
#     crosstab JOIN_GZ V450_GZ                joined / not joined per Stage 450 verdict (labels must agree)
#     summ OUT...                             per-file tallies (joined / not joined, by rule, by label group)
#     recheck OUT                             re-check every witness in OUT (JSONL, or .gz) against its set row by
#                                             replay (a relative set path is resolved against probes/)
#
# Memory: single process; the term store is per search (dropped after each join call).
import gzip
import json
import os
import sys
import time
from collections import Counter
from typing import NamedTuple

import stage447_sep as P
import stage449_desc as D
import stage450_gf as G

# Global, deliberately (as stage447_sep does at 100,000): the store's from447/to447, rewrite/inst and the replay of
# stage447_sep recurse along term depth (hnf_size <= 200,000 leaves at round 1). Importers inherit the higher limit.
sys.setrecursionlimit(200000)

FORMAT = 'stage451-join/1'
TAU1, TAU2 = 'S (S (S S) S) (S S S)', 'S (S S (S S S)) (S (S S S) S)'
MODES = ('plain', 'generic', 'twin')


class Bounds(NamedTuple):
    depth: int = 30              # join recursion depth
    offset: int = 16             # head-offset alignment i + j <= offset
    nf_steps: int = 400          # LO normalisation of a subterm: steps ...
    nf_size: int = 4000          # ... and term size
    hnf_steps: int = 300         # head normalisation: steps ...
    hnf_size: int = 200000       # ... and term size (also the head reducts of the alignment)
    max_calls: int = 200000      # join nodes per search (and again for the witness extraction)
    rule_size: int = 40          # application rule: largest f
    rule_steps: int = 200        # ... steps of f V to its normal form
    rule_term: int = 400         # ... size of f V's reducts
    rule_total: int = 20000      # rule steps in one bottom-up rewrite of a term
    rules: tuple = MODES         # modes, tried in order


def bounds_for(B):
    """round B >= 1: every numeric bound strictly increasing in B; B = 1 is Bounds() (P18's settings)"""
    d = Bounds()
    return Bounds(*(x * B for x in d[:-1]), rules=d.rules)


class Witness(NamedTuple):
    t: str
    u: str
    rule: str                    # the mode that found it
    steps_t: tuple               # redex paths (L = function, R = argument) for stage447_sep.replay
    steps_u: tuple

    def to_json(self):
        obj = {'format': FORMAT, 't': self.t, 'u': self.u, 'rule': self.rule,
               'steps_t': list(self.steps_t), 'steps_u': list(self.steps_u)}
        return json.dumps(obj, sort_keys=True, separators=(',', ':'))

    @staticmethod
    def from_json(s):
        obj = json.loads(s) if isinstance(s, str) else s
        if obj.get('format') != FORMAT:
            raise ValueError('not a %s witness' % FORMAT)
        return Witness(obj['t'], obj['u'], obj['rule'], tuple(obj['steps_t']), tuple(obj['steps_u']))


_LR = frozenset('LR')


def check(t, u, w):
    """True iff w is bound to (t, u) and replays both sides to one term"""
    try:
        if isinstance(t, str):
            t = P.parse(t)
        if isinstance(u, str):
            u = P.parse(u)
        if w.t != P.show(t) or w.u != P.show(u):
            return False
        if not all(isinstance(p, str) and set(p) <= _LR for p in tuple(w.steps_t) + tuple(w.steps_u)):
            return False
        return P.replay(t, w.steps_t) == P.replay(u, w.steps_u)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, RecursionError):
        return False


# --- hash-consed terms (ints: 0 = S) ---------------------------------------------------------------------------------
class _Store:
    def __init__(self):
        self.tab = {}
        self.fun = [None]
        self.arg = [None]
        self.sz = [1]

    def app(self, f, a):
        k = (f, a)
        r = self.tab.get(k)
        if r is None:
            r = self.tab[k] = len(self.fun)
            self.fun.append(f)
            self.arg.append(a)
            self.sz.append(self.sz[f] + self.sz[a])
        return r

    def spine(self, t):
        xs = []
        while t != 0:
            xs.append(self.arg[t])
            t = self.fun[t]
        return xs[::-1]

    def unspine(self, xs):
        h = 0
        for x in xs:
            h = self.app(h, x)
        return h

    def is_redex(self, t):
        f = self.fun
        return t != 0 and f[t] != 0 and f[f[t]] != 0 and f[f[f[t]]] == 0

    def contract(self, t):
        z, y, x = self.arg[t], self.arg[self.fun[t]], self.arg[self.fun[self.fun[t]]]
        return self.app(self.app(x, z), self.app(y, z))

    def head_step(self, t):
        xs = self.spine(t)
        if len(xs) < 3:
            return None
        h = self.app(self.app(xs[0], xs[2]), self.app(xs[1], xs[2]))
        for x in xs[3:]:
            h = self.app(h, x)
        return h

    def lo_path(self, t):
        st = [(t, '')]
        while st:
            v, p = st.pop()
            if v == 0:
                continue
            if self.is_redex(v):
                return p
            st.append((self.arg[v], p + 'R'))
            st.append((self.fun[v], p + 'L'))
        return None

    def step_at(self, t, p):
        nodes = []
        for c in p:
            nodes.append(t)
            t = self.fun[t] if c == 'L' else self.arg[t]
        t = self.contract(t)
        for node, c in zip(reversed(nodes), reversed(p)):
            t = self.app(t, self.arg[node]) if c == 'L' else self.app(self.fun[node], t)
        return t

    def from447(self, t):
        return 0 if t == P.S else self.app(self.from447(t[0]), self.from447(t[1]))

    def to447(self, t):
        return P.S if t == 0 else (self.to447(self.fun[t]), self.to447(self.arg[t]))


# --- the application rule: f V -> n(V) along LO paths, V an opaque variable -------------------------------------------
_V = 'V'


def _isapp(t):
    return isinstance(t, tuple)


def _var_lo_path(t):
    st = [(t, '')]
    while st:
        v, p = st.pop()
        if not _isapp(v):
            continue
        if _isapp(v[0]) and _isapp(v[0][0]) and v[0][0][0] == P.S:
            return p
        st.append((v[1], p + 'R'))
        st.append((v[0], p + 'L'))
    return None


def _var_step(t, p):
    if p == '':
        x, y, z = t[0][0][1], t[0][1], t[1]
        return ((x, z), (y, z))
    return (_var_step(t[0], p[1:]), t[1]) if p[0] == 'L' else (t[0], _var_step(t[1], p[1:]))


def _var_size(t):
    return _var_size(t[0]) + _var_size(t[1]) if _isapp(t) else 1


def var_normalise(f, steps, term):
    """(n(V), paths) for f V with an LO normal form within `steps` steps and `term` leaves and >= 1 step, else None"""
    t, paths = (f, _V), []
    for _ in range(steps):
        p = _var_lo_path(t)
        if p is None:
            return (t, tuple(paths)) if paths else None
        t = _var_step(t, p)
        paths.append(p)
        if _var_size(t) > term:
            return None
    return None


# --- one search ------------------------------------------------------------------------------------------------------
class _Budget(Exception):
    pass


class _RuleCap(_Budget):
    pass


class _NoWitness(Exception):
    pass


class _Search:
    def __init__(self, bounds, mode):
        self.b = bounds
        self.mode = mode
        self.T = _Store()
        self.nf_memo, self.hnf_memo, self.memo = {}, {}, {}
        self.rule_memo, self.tw_memo = {}, {}
        self.calls = 0
        if mode == 'twin':
            self.taus = {self.T.from447(P.parse(TAU1)), self.T.from447(P.parse(TAU2))}

    # normal forms ---------------------------------------------------------------------------------------------------
    def nf(self, t):
        r = self.nf_memo.get(t, -1)
        if r == -1:
            r = None
            v = t
            for _ in range(self.b.nf_steps + 1):
                p = self.T.lo_path(v)
                if p is None:
                    r = v
                    break
                v = self.T.step_at(v, p)
                if self.T.sz[v] > self.b.nf_size:
                    break
            self.nf_memo[t] = r
        return r

    def to_nf(self, t):
        steps = []
        while True:
            p = self.T.lo_path(t)
            if p is None:
                return t, steps
            t = self.T.step_at(t, p)
            steps.append(p)

    def hnf(self, t):
        """(hnf, head steps) within (hnf_steps, hnf_size), or (None, None)"""
        r = self.hnf_memo.get(t)
        if r is None:
            r = (None, None)
            u, k = t, 0
            for _ in range(self.b.hnf_steps):
                v = self.T.head_step(u)
                if v is None:
                    r = (u, k)
                    break
                if self.T.sz[v] > self.b.hnf_size:
                    break
                u, k = v, k + 1
            else:
                if self.T.head_step(u) is None:
                    r = (u, k)
            self.hnf_memo[t] = r
        return r

    def head_path_steps(self, t, k):
        steps = []
        for _ in range(k):
            steps.append('L' * (len(self.T.spine(t)) - 3))
            t = self.T.head_step(t)
        return t, steps

    # the application rule -------------------------------------------------------------------------------------------
    def rule(self, f):
        if f in self.rule_memo:
            return self.rule_memo[f]
        r = None
        if self.mode == 'twin':
            ok = f in self.taus
        else:
            ok = self.T.sz[f] <= self.b.rule_size and self.nf(f) == f
        if ok:
            r = var_normalise(self.T.to447(f), self.b.rule_steps, self.b.rule_term)
        self.rule_memo[f] = r
        return r

    def inst(self, n, a):
        if n == _V:
            return a
        if n == P.S:
            return 0
        return self.T.app(self.inst(n[0], a), self.inst(n[1], a))

    def rewrite(self, t):
        """(t', number of rule steps): every applied rule occurrence rewritten, bottom-up; raises _RuleCap past
        (rule_total, hnf_size). The steps themselves are produced by rewrite_steps (witness extraction only)."""
        if self.mode == 'plain' or t == 0:
            return t, 0
        r = self.tw_memo.get(t)
        if r is None:
            f, nf_ = self.rewrite(self.T.fun[t])
            a, na = self.rewrite(self.T.arg[t])
            rl = self.rule(f)
            if rl is not None:
                r = (self.inst(rl[0], a), nf_ + na + len(rl[1]))
            else:
                r = (self.T.app(f, a), nf_ + na)
            if r[1] > self.b.rule_total or self.T.sz[r[0]] > self.b.hnf_size:
                raise _RuleCap()
            self.tw_memo[t] = r
        return r

    def rewrite_steps(self, t, prefix, out):
        """append the redex paths of rewrite(t) (each prefixed) to out, in the order they are performed"""
        if self.mode == 'plain' or t == 0 or self.rewrite(t)[1] == 0:
            return
        f = self.T.fun[t]
        self.rewrite_steps(f, prefix + 'L', out)
        self.rewrite_steps(self.T.arg[t], prefix + 'R', out)
        rl = self.rule(self.rewrite(f)[0])
        if rl is not None:
            out.extend(prefix + p for p in rl[1])

    def heads_rec(self, t, K):
        """[(t_i, steps to t_i)] for i = 0..: head steps (each followed by the rule rewrite)"""
        out = [(t, [])]
        steps = []
        for _ in range(K):
            n = len(self.T.spine(t))
            v = self.T.head_step(t)
            if v is None or self.T.sz[v] > self.b.hnf_size:
                break
            steps = steps + ['L' * (n - 3)]
            extra = []
            self.rewrite_steps(v, '', extra)
            t = self.rewrite(v)[0]
            steps = steps + extra
            out.append((t, steps))
        return out

    # the search -----------------------------------------------------------------------------------------------------
    def join(self, t, u, d):
        if t == u:
            return True
        key = (t, u, d)
        if key in self.memo:
            return self.memo[key]
        self.calls += 1
        if self.calls > self.b.max_calls:
            raise _Budget()
        self.memo[key] = None
        r = self._join(t, u, d)
        self.memo[key] = r
        return r

    def _join(self, t, u, d):
        t2, u2 = self.rewrite(t)[0], self.rewrite(u)[0]
        if (t2, u2) != (t, u):
            return self.join(t2, u2, d)
        nt, nu = self.nf(t), self.nf(u)
        if nt is not None and nu is not None:
            return nt == nu
        if d == 0:
            return None
        ht, hu = self.hnf(t)[0], self.hnf(u)[0]
        if ht is not None and hu is not None:
            a, b = self.T.spine(ht), self.T.spine(hu)
            if len(a) != len(b):
                return False
            for x, y in zip(a, b):
                r = self.join(x, y, d - 1)
                if r is not True:
                    return r if r is False else None
            return True
        if (ht is None) != (hu is None):
            return None
        for _, _, a, b in self._alignments(t, u):
            if all(self.join(p, q, d - 1) is True for p, q in zip(a, b)):
                return True
        return None

    def _alignments(self, t, u):
        K = self.b.offset
        ts, us = self.heads_rec(t, K), self.heads_rec(u, K)
        for i, (x, sx) in enumerate(ts):
            for j, (y, sy) in enumerate(us):
                if i + j > K:
                    continue
                a, b = self.T.spine(x), self.T.spine(y)
                if len(a) == len(b):
                    yield sx, sy, a, b

    # witness extraction: the same decisions, recording the steps -----------------------------------------------------
    def witness(self, t, u, d):
        """(common reduct, steps_t, steps_u) for a pair join() called True"""
        if t == u:
            return t, [], []
        t2, u2 = self.rewrite(t)[0], self.rewrite(u)[0]
        st0, su0 = [], []
        self.rewrite_steps(t, '', st0)
        self.rewrite_steps(u, '', su0)
        if (t2, u2) != (t, u):
            c, a, b = self.witness(t2, u2, d)
            return c, list(st0) + a, list(su0) + b
        nt, nu = self.nf(t), self.nf(u)
        if nt is not None and nu is not None:
            a, sa = self.to_nf(t)
            b, sb = self.to_nf(u)
            if a != b:
                raise _NoWitness()
            return a, sa, sb
        (ht, kt), (hu, ku) = self.hnf(t), self.hnf(u)
        if ht is not None and hu is not None:
            cands = [(self.head_path_steps(t, kt)[1], self.head_path_steps(u, ku)[1],
                      self.T.spine(ht), self.T.spine(hu))]
        else:
            cands = self._alignments(t, u)
        for sx, sy, a, b in cands:
            if len(a) != len(b) or not all(self.join(p, q, d - 1) is True for p, q in zip(a, b)):
                continue
            n = len(a)
            items, st, su = [], list(sx), list(sy)
            for k, (p, q) in enumerate(zip(a, b)):
                pre = 'L' * (n - 1 - k) + 'R'
                c, sp, sq = self.witness(p, q, d - 1)
                items.append(c)
                st += [pre + s for s in sp]
                su += [pre + s for s in sq]
            return self.T.unspine(items), st, su
        raise _NoWitness()


def _attempt(t, u, bounds, mode):
    """one search in `mode`: (steps_t, steps_u) or None, and a reason"""
    S = _Search(bounds, mode)
    a, b = S.T.from447(t), S.T.from447(u)
    try:
        r = S.join(a, b, bounds.depth)
    except _RuleCap:
        return None, 'rule_cap'
    except _Budget:
        return None, 'max_calls'
    if r is not True:
        return None, 'no-join' if r is False else 'undecided'
    S.calls = 0                                 # the extraction gets its own max_calls
    try:
        _, st, su = S.witness(a, b, bounds.depth)
    except _RuleCap:
        return None, 'rule_cap'
    except _Budget:
        return None, 'max_calls'
    except _NoWitness:
        return None, 'no-witness'
    return (tuple(st), tuple(su)), 'joined'


def join_detail(t, u, bounds=None):
    """(Witness | None, {mode: reason}): the modes of bounds.rules in order, the first replayed witness"""
    b = bounds or Bounds()
    ts, us = P.show(t), P.show(u)
    why = {}
    if t == u:
        return Witness(ts, us, 'equal', (), ()), why
    for mode in b.rules:
        if mode not in MODES:
            raise ValueError('unknown mode %r' % mode)
        steps, why[mode] = _attempt(t, u, b, mode)
        if steps is None:
            continue
        w = Witness(ts, us, mode, steps[0], steps[1])
        if check(t, u, w):
            return w, why
        why[mode] = 'replay-mismatch'
    return None, why


def join(t, u, bounds=None):
    """a replayed common-reduct Witness for (t, u), or None (not found within bounds)"""
    return join_detail(t, u, bounds)[0]


# --- DESC-GF with the joiner as its convertible half -----------------------------------------------------------------
def desc_gf_join_dovetail(t, u, max_round=None):
    """per round B = 1, 2, ...: the joiner at bounds_for(B), then desc_gf(t, u, stage450_gf.bounds_for(B)); the first
    'separated' / 'convertible' verdict (round in stats['round']); a finite max_round gives undecided(..., max_round).
    The joiner's round-B work precedes desc_gf's: it cannot change a verdict (sound + Church-Rosser), only delay a
    separation by the joiner's cost (bounded by bounds_for(B); seconds at B = 1 on every set tried)."""
    r = D.Result('undecided', (), None, {'round': 0})
    B = 0
    while max_round is None or B < max_round:
        B += 1
        w, why = join_detail(t, u, bounds_for(B))
        if w is not None:
            cert = D.Cert(w.t, w.u, 'convertible', witness=(w.steps_t, w.steps_u))
            if not D.recheck(cert.to_json(), t, u):
                raise AssertionError('joiner witness rejected by stage449_desc.recheck')
            return D.Result('convertible', (), cert, {'phase': 'JOIN', 'round': B, 'join_rule': w.rule,
                                                      'join': why})
        r = G.desc_gf(t, u, G.bounds_for(B))
        r.stats['round'] = B
        r.stats['join'] = why
        if r.verdict in ('separated', 'convertible'):
            return r
    hit = set(r.bounds_hit) | {'max_round'}
    return D.Result('undecided', tuple(x for x in G.BOUND_NAMES if x in hit), None, dict(r.stats, round=B))


# --- CLI -------------------------------------------------------------------------------------------------------------
def census(setname, outp, start=0, count=None):
    rows = P.read_set(setname)
    rows = rows[start:] if count is None else rows[start:start + count]
    with open(outp, 'w') as f:
        for k, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            w, why = join_detail(t, u, bounds_for(1))
            rec = {'set': setname, 'i': start + k, 'label': lab, 'joined': w is not None, 'why': why}
            if w is not None:
                rec.update(rule=w.rule, n_t=len(w.steps_t), n_u=len(w.steps_u),
                           common_size=P.size(P.replay(t, w.steps_t)), witness=w.to_json())
            rec['sec'] = round(time.time() - t0, 3)            # reported only; no verdict depends on it
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()


HERE = os.path.dirname(os.path.abspath(__file__))


def dovetail(setname, outp, R, start=0, count=None):
    """desc_gf_join_dovetail(t, u, R) on every row: JSONL {set, i, label, verdict, round, phase, checked}"""
    rows = _read_set(setname)
    rows = rows[start:] if count is None else rows[start:start + count]
    with open(outp, 'w') as f:
        for k, (a, b, lab) in enumerate(rows):
            t, u = P.parse(a), P.parse(b)
            t0 = time.time()
            r = desc_gf_join_dovetail(t, u, R)
            rec = {'set': setname, 'i': start + k, 'label': lab, 'verdict': r.label(), 'round': r.stats.get('round'),
                   'phase': r.stats.get('phase'), 'join': r.stats.get('join')}
            if r.cert is not None:
                rec['checked'] = D.recheck(r.cert.to_json(), t, u)
            rec['sec'] = round(time.time() - t0, 3)            # reported only
            f.write(json.dumps(rec, sort_keys=True) + '\n')
            f.flush()


def load(path):
    f = gzip.open(path, 'rt') if path.endswith('.gz') else open(path)
    with f:
        return [json.loads(x) for x in f if x.strip()]


def _read_set(name):
    if name in P.SETS or os.path.isabs(name) or os.path.exists(name):
        return P.read_set(name)
    return P.read_set(os.path.join(HERE, name))               # a set path relative to probes/


def recheck(path):
    """(records, witnesses re-checked, accepted) for a census JSONL file, each witness bound to its set row"""
    recs = load(path)
    n = ok = 0
    rows = {}
    for r in recs:
        if not r['joined']:
            continue
        if r['set'] not in rows:
            rows[r['set']] = _read_set(r['set'])
        a, b, _ = rows[r['set']][r['i']]
        n += 1
        ok += check(a, b, Witness.from_json(r['witness']))
    return len(recs), n, ok


def summ(path):
    recs = load(path)
    c = Counter('joined:' + r['rule'] if r['joined'] else 'not:' + ','.join('%s=%s' % kv for kv in r['why'].items())
                for r in recs)
    steps = sorted(r['n_t'] + r['n_u'] for r in recs if r['joined'])
    out = {'rows': len(recs), 'joined': len(steps), 'by': dict(sorted(c.items()))}
    if steps:
        out.update(steps_median=steps[len(steps) // 2], steps_max=steps[-1],
                   common_max=max(r['common_size'] for r in recs if r['joined']))
    out['sec_total'] = round(sum(r['sec'] for r in recs), 1)
    return out


def compact(outp, pairs):
    """pairs = [(set name, census JSONL)]: one gzip JSONL of {set, i, label, joined, rule, why} (no witnesses)"""
    with gzip.GzipFile(outp, 'wb', mtime=0) as g:
        for name, path in pairs:
            for r in load(path):
                rec = {'set': name, 'i': r['i'], 'label': r['label'], 'joined': r['joined'], 'rule': r.get('rule'),
                       'why': r['why']}
                g.write((json.dumps(rec, sort_keys=True) + '\n').encode())


def crosstab(join_gz, v450_gz):
    """{set: Counter((stage450 verdict, joined))} over the rows of join_gz; labels must agree with v450_gz"""
    v = {}
    with gzip.open(v450_gz, 'rt') as f:
        for line in f:
            if line.startswith('#'):
                continue
            s, i, verd, src, si, lab = line.rstrip('\n').split('\t')
            if verd == 'separated-r2':
                v[(s, int(i))] = ('separated-r2', v[(s, int(i))][1])
            else:
                v[(s, int(i))] = (verd, lab)
    out = {}
    for r in load(join_gz):
        verd, lab = v[(r['set'], r['i'])]
        if lab != r['label']:
            raise AssertionError('label mismatch at %s #%d' % (r['set'], r['i']))
        grp = r['set'] + (' ' + lab.split()[0] if r['set'] == 'ctx7' else '')
        out.setdefault(grp, Counter())[(verd, 'joined' if r['joined'] else 'not')] += 1
    return out


def main(argv):
    if argv and argv[0] == 'census' and len(argv) in (3, 5, 7):
        kw = {}
        for i in range(3, len(argv), 2):
            kw[{'--start': 'start', '--count': 'count'}[argv[i]]] = int(argv[i + 1])
        census(argv[1], argv[2], **kw)
    elif argv and argv[0] == 'dovetail' and len(argv) in (4, 6, 8):
        kw = {}
        for i in range(4, len(argv), 2):
            kw[{'--start': 'start', '--count': 'count'}[argv[i]]] = int(argv[i + 1])
        dovetail(argv[1], argv[2], int(argv[3]), **kw)
    elif argv and argv[0] == 'compact' and len(argv) >= 3:
        compact(argv[1], [tuple(x.split('=', 1)) for x in argv[2:]])
    elif argv and argv[0] == 'crosstab' and len(argv) == 3:
        for grp, c in crosstab(argv[1], argv[2]).items():
            print(grp, sum(c.values()), dict(sorted(c.items())))
    elif argv and argv[0] == 'summ' and len(argv) >= 2:
        for p in argv[1:]:
            print(os.path.basename(p), json.dumps(summ(p), sort_keys=True))
    elif argv and argv[0] == 'recheck' and len(argv) == 2:
        n, k, ok = recheck(argv[1])
        print('records %d, witnesses %d, accepted %d, rejected %d' % (n, k, ok, k - ok))
        if ok != k:
            raise SystemExit(1)
    else:
        raise SystemExit('usage: census SET OUT [--start N --count N] | dovetail SET OUT R [--start N --count N] | summ OUT... | recheck OUT | compact OUT_GZ NAME=JSONL... | crosstab JOIN_GZ V450_GZ')


if __name__ == '__main__':
    main(sys.argv[1:])
