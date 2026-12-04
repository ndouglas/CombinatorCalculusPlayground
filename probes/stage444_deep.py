# Stage 444: the C32-deep probe -- the peel recursion on residuals (hnf-exposure / absorbed / budget, by level).
# Lean (Universality/Exposure.lean, exposure_level1, modulo HnfOracle + TopTerm): along the head reduction of a
# head-divergent t with an unapplied inert occurrence Y (a planted S normal form y), the residuals are ABSORBED (no
# unapplied residual from some step on) or some PERMANENT item carries an unapplied residual (E0 bare, or `Carries`).
# C32(b), the twin form, needs more: the recursion must END at a NORMAL-FORM node exposing Y (then two twins give
# distinct normal forms).  C32-deep is the open part: an exposed item may again hold or absorb the residual one level
# deeper, and nothing bounds the number of levels.  This probe measures that recursion along the CANONICAL path (the
# level-1 theorem's item, i.e. the first carrying permanent item):
#   level l, node u_l (u_1 = the marked t): head-reduce u_l (marked machine: Y inert; a Y reaching the head with
#   arguments is UNMARKED -- replaced by y, which fires -- so the run is the real head reduction).  absorbed (no
#   unapplied Y anywhere at some step) -> outcome 'absorbed'; else c_l = the first entry (creation order) that is
#   permanent within the window (created at step kc, index i, min_{k'>kc} L_k' >= i + 4) and carries; none -> 'budget'
#   (held in the window), created after half the window -> 'budget' (late).  Then SETTLE c_l: head-reduce it;
#     * head reduct = bare Y                        -> 'nf' (hnf-exposure), E0;
#     * an hnf (S with <= 2 args, or a v-atom head)  -> peel into its carrying arguments, left to right (the hnf
#       arguments are convertibility invariants); an argument that settles to Y gives the shape at this node: E1
#       (S Y ..), E2 (S a Y), A (argument of a v-head); a carrying argument that settles 'nf' makes the node 'nf'
#       (a Boehm path of hnf peels ending at a normal-form node whose argument is Y; NON-carrying parts are not
#       normalised -- they are identical in both twins up to applied residuals);
#     * head-divergent (no hnf within the head-step cap) -> 'deeper': u_{l+1} = that node (the item itself, kind 'I',
#       or a carrying hnf argument of its reduct, kind 'H'); level + 1;
#     * every carrying part absorbed -> 'absorbed' (where = 'item').
#   'nf' wins over 'deeper' over 'budget' over 'absorbed' among the arguments of one hnf.
#   LABEL (Stage 444 write-up): the outcome KEY 'nf' (kept in the code and pinned by the tests) is PRINTED as
#   'hnf-exposure': the carrying argument path settles to a node with Y as a direct argument (E0/E1/E2/A), but the
#   OTHER arguments of the nodes on that path are not normalised, so the count is an UPPER BOUND on literal
#   normal-form exposure along the canonical path (and, the canonical path being one of many, not a bound on
#   exposure along some other peel path).
#   If u_{l+1} equals an earlier u_j (same hash-consed node) the deterministic recursion repeats forever: 'budget'
#   with why = 'cycle' (a certificate, modulo the operational divergence test, that the canonical path never ends).
# Caps (every one ends the run as 'budget' with a reason): N_HEAD head steps per head run (3,000), MAX_LEVELS levels
# (10), SETTLE_RUNS head runs per settle (20), MAX_NODES live nodes in the per-item hash-consed Store (200,000; one
# fresh Store per (term, position) item -- the reset).  Rendering is capped (show(.., cap)).  "Divergent" means "no
# hnf within N_HEAD head steps", the operational reading used by I9.
# Candidate level measures (per level, on the item c_l): shape rank (E0 < E1 < E2 < R < A, classify_item: the
# shallowest unapplied Y's parent), leaves of c_l (Y = 1 leaf), residual copies (unapplied Y occurrences in c_l as a
# tree), depth of the shallowest unapplied Y (tree depth); also the node size |u_l|.  monotonicity() counts, over
# consecutive levels of every run, decreasing / equal / increasing transitions: a measure that strictly decreases in
# every transition would be the C32-deep handle.
# Data sets (as I9, docs/rta97-i9-recon-2026-12-04.md; files in the session scratchpad, not committed):
#   h8  : h8_nohnf11.tsv  -- the 4,092 head-divergent terms <= 11 leaves (TSV id, leaves, term); `gen N` regenerates
#         the list (every S-term <= N leaves with no hnf within N_HEAD head steps; N = 11 gives 4,092);
#   rnd : i9_rnd14.tsv    -- 2,000 random head-divergent 12-14-leaf terms (probes/prototypes/stage444/i9_gen.py, seed 9);
#   a3  : a3_terms.txt    -- the 735 'not-tower' non-regular sub-engines (v<n> renamed v1; v0/v1 inert atoms).
#   Y is planted at every unapplied position holding a pure-S normal form, at most POSCAP = 12 per term, spread
#   evenly (the I9 rule).
# Usage: python3 probes/stage444_deep.py run SET FILE START COUNT OUT   -> one chunk (<= 200 terms) appended to OUT (jsonl)
#        python3 probes/stage444_deep.py summary h8=F rnd=F a3=F        -> the summary (committed as stage444_deep.out)
#        python3 probes/stage444_deep.py gen N OUT                      -> head-divergent terms <= N leaves (TSV)
#        python3 probes/stage444_deep.py small                          -> the 20-term test census (pinned in the tests)
#        python3 probes/stage444_deep.py trace TERM PATH                -> one deep_trace, printed
# Single process; run every chunk under memguard (bash memguard.sh 2500 timeout 900 python3 ...).
import sys, json, time, resource
from collections import deque, Counter
from contextlib import contextmanager

S, V0, Y, V1, NATOMS = 0, 1, 2, 3, 4
NAMES = ['S', 'v0', 'Y', 'v1']
N_HEAD, MAX_LEVELS, SETTLE_RUNS, MAX_NODES, POSCAP = 3000, 10, 20, 200_000, 12
SHAPE_RANK = {'E0': 0, 'E1': 1, 'E2': 2, 'R': 3, 'A': 4}
INF = 1 << 60


@contextmanager
def _deep():
    old = sys.getrecursionlimit(); sys.setrecursionlimit(max(old, 100000))
    try: yield
    finally: sys.setrecursionlimit(old)


class Budget(Exception):
    pass


class Store:
    """hash-consed terms over S, v0, Y, v1; UA[u] = Y occurs unapplied in u; SZ = leaves (capped)"""
    __slots__ = ('L', 'R', 'APP', 'UA', 'SZ', 'cap')

    def __init__(self, cap=MAX_NODES):
        self.L = [None] * NATOMS; self.R = [None] * NATOMS; self.APP = {}
        self.UA = [False, False, True, False]; self.SZ = [1, 1, 1, 1]; self.cap = cap

    def app(self, a, b):
        k = (a, b); i = self.APP.get(k)
        if i is None:
            i = len(self.L)
            if i > self.cap: raise Budget('nodes')
            self.APP[k] = i; self.L.append(a); self.R.append(b)
            self.UA.append((a != Y and self.UA[a]) or self.UA[b])
            self.SZ.append(min(self.SZ[a] + self.SZ[b], 1 << 62))
        return i

    def parse(self, s):
        toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = [0]

        def atom():
            tk = toks[pos[0]]; pos[0] += 1
            if tk == '(':
                t = expr(); pos[0] += 1; return t
            return NAMES.index(tk)

        def expr():
            t = atom()
            while pos[0] < len(toks) and toks[pos[0]] != ')':
                t = self.app(t, atom())
            return t
        return expr()

    def spine(self, t):
        a = []
        while t >= NATOMS:
            a.append(self.R[t]); t = self.L[t]
        return t, a                      # head, args LAST-FIRST

    def show(self, t, cap=200):
        out = []

        def go(t, paren):
            if len(out) > cap: return
            if t < NATOMS: out.append(NAMES[t]); return
            if paren: out.append('(')
            go(self.L[t], False); out.append(' '); go(self.R[t], True)
            if paren: out.append(')')
        with _deep(): go(t, False)
        s = ''.join(out)
        return s if len(s) <= cap else s[:cap] + '...'

    def is_nf(self, t):
        """pure-S normal form (no v-atoms, no Y)"""
        h, a = self.spine(t)
        return h == S and len(a) <= 2 and all(self.is_nf(x) for x in a)


def positions(st, t):
    """unapplied positions (right children) of t holding a pure-S normal form: [(path, node)]"""
    out = []

    def go(u, path):
        if u < NATOMS: return
        r = st.R[u]
        if st.is_nf(r): out.append((path + 'R', r))
        go(st.L[u], path + 'L'); go(r, path + 'R')
    go(t, '')
    return out


def capped(ps, cap=POSCAP):
    if len(ps) <= cap: return ps
    step = len(ps) / cap
    return [ps[int(i * step)] for i in range(cap)]


def at(st, t, path):
    for c in path: t = st.L[t] if c == 'L' else st.R[t]
    return t


def replace_at(st, t, path, new):
    if not path: return new
    if path[0] == 'L': return st.app(replace_at(st, st.L[t], path[1:], new), st.R[t])
    return st.app(st.L[t], replace_at(st, st.R[t], path[1:], new))


def run(st, t, yreal, n=N_HEAD):
    """marked head reduction of t for <= n S-steps (stack[0] = last argument).  stop: 'cap' | 'hnf' (S, < 3 args) |
    'vhead' | 'Ybare' (the reduct is Y).  Ls[k] = stack length before step k; C[k] = carrying entries before step k;
    created = carrying entries in creation order (step, index, node)."""
    UA = st.UA
    h, a = st.spine(t)
    stk = list(a); ua = [UA[x] for x in stk]; cnt = sum(ua)
    created = [(-1, i, x) for i, x in enumerate(stk) if ua[i]]
    Ls, C = [], []
    yh, ya = st.spine(yreal)
    k = 0; stop = 'cap'
    while k < n:
        if h == Y:
            if not stk: stop = 'Ybare'; break
            for x in ya: stk.append(x); ua.append(False)     # unmark: y (pure S) takes the head
            h = yh; continue
        if h != S: stop = 'vhead'; break
        L = len(stk)
        if L < 3: stop = 'hnf'; break
        Ls.append(L); C.append(cnt)
        x = stk.pop(); y = stk.pop(); z = stk.pop()
        cnt -= ua.pop() + ua.pop() + ua.pop()
        for node in (st.app(y, z), z) + tuple(st.spine(x)[1]):
            f = UA[node]; stk.append(node); ua.append(f); cnt += f
            if f: created.append((k, len(stk) - 1, node))
        h = st.spine(x)[0]
        k += 1
    return dict(Ls=Ls, C=C, created=created, stop=stop, steps=k, stk=stk, h=h, cnt=cnt)


def absorbed(res):
    return 0 in res['C'] or (res['cnt'] == 0 and res['h'] != Y)


def first_item(res):
    """(kc, i, node) of the first carrying entry permanent within the window, or None; 'late' if created after n/2"""
    Ls = res['Ls']; n = len(Ls)
    SM = [INF] * (n + 1)
    for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
    for kc, i, node in res['created']:
        if SM[kc + 1] >= i + 4:
            return ('late', kc, i, node) if kc > n // 2 else ('ok', kc, i, node)
    return None


def classify_item(st, c):
    """shape of the shallowest unapplied Y in c (BFS over spine arguments): E0 / E1 / E2 / R / A, and that BFS depth"""
    if c == Y: return 'E0', 0
    q = deque([(c, 0)]); seen = set()
    while q:
        u, d = q.popleft()
        if u < NATOMS or u in seen or not st.UA[u]: continue
        seen.add(u)
        h, a = st.spine(u); args = a[::-1]
        for j, x in enumerate(args):
            if x == Y:
                if h == S: return ('E1' if j == 0 else 'E2' if j == 1 else 'R'), d
                return 'A', d
        for x in args: q.append((x, d + 1))
    return '?', -1


def ua_stats(st, c):
    """(copies, depth): number of unapplied Y occurrences in c as a tree, depth of the shallowest (tree depth)"""
    memo = {}; stack = [c]
    while stack:
        u = stack[-1]
        if u in memo: stack.pop(); continue
        if u == Y: memo[u] = (1, 0); stack.pop(); continue
        if u < NATOMS or not st.UA[u]: memo[u] = (0, INF); stack.pop(); continue
        a, b = st.L[u], st.R[u]
        todo = [x for x in ((a,) if a != Y else ()) + (b,) if x not in memo]
        if todo: stack.extend(todo); continue
        ca, da = memo[a] if a != Y else (0, INF)
        cb, db = memo[b]
        memo[u] = (ca + cb, 1 + min(da, db)); stack.pop()
    return memo[c]


def measures(st, c):
    shape, bfs = classify_item(st, c)
    copies, depth = ua_stats(st, c)
    return dict(shape=shape, size=st.SZ[c], copies=copies, depth=depth, bfs=bfs)


def settle(st, u, yreal, ctx):
    """('nf', shape, peel) | ('deeper', node, res) | ('absorbed',) | ('budget', why); u carries
    ('nf' = hnf-exposure: the carrying path settles to Y; the other arguments are not normalised)"""
    if u == Y: return ('nf', 'E0', 0)
    if not st.UA[u]: return ('absorbed',)
    ctx['runs'] += 1
    if ctx['runs'] > SETTLE_RUNS: return ('budget', 'settle')
    res = run(st, u, yreal); ctx['steps'] += res['steps']
    if res['stop'] == 'cap':
        return ('absorbed',) if absorbed(res) else ('deeper', u, res)
    if res['stop'] == 'Ybare': return ('nf', 'E0', 0)
    head = res['h']; outs = []
    for j, a in enumerate(reversed(res['stk'])):
        if not st.UA[a]: continue
        o = settle(st, a, yreal, ctx)
        if o[0] == 'nf':
            if o[1] == 'E0' and o[2] == 0:
                return ('nf', ('E1' if j == 0 else 'E2') if head == S else 'A', 0)
            return ('nf', o[1], o[2] + 1)
        outs.append(o)
    for kind in ('deeper', 'budget'):
        for o in outs:
            if o[0] == kind: return o
    return ('absorbed',)


def deep_trace(t, pos, budget=None):
    """the canonical peel recursion for the term string t with Y planted at path pos (a right child holding a pure-S
    normal form).  Returns dict(outcome in {nf, absorbed, budget}, levels, why, shape, peel, steps, per_level=[...])"""
    b = dict(nodes=MAX_NODES, levels=MAX_LEVELS)
    b.update(budget or {})
    st = Store(b['nodes'])
    with _deep():
        term = st.parse(t)
        assert pos and pos[-1] == 'R', pos
        sub = at(st, term, pos)
        assert st.is_nf(sub), 'planted subterm is not a pure-S normal form'
        node = replace_at(st, term, pos, Y)
        out = dict(outcome=None, levels=0, why=None, shape=None, peel=None, steps=0, per_level=[])
        try:
            res = run(st, node, sub); out['steps'] += res['steps']
            if res['stop'] != 'cap':
                raise ValueError('t is not head-divergent within %d head steps' % N_HEAD)
            level = 1; path = []
            while True:
                rec = dict(level=level, node_size=st.SZ[node]); out['per_level'].append(rec); out['levels'] = level
                if absorbed(res):
                    out.update(outcome='absorbed', why='run'); break
                it = first_item(res)
                if it is None or it[0] == 'late':
                    out.update(outcome='budget', why='held' if it is None else 'late'); break
                _, kc, i, c = it
                rec.update(measures(st, c)); rec.update(hold=kc + 1, idx=i)
                ctx = dict(runs=0, steps=0)
                o = settle(st, c, sub, ctx); out['steps'] += ctx['steps']
                if o[0] == 'nf':
                    out.update(outcome='nf', shape=o[1], peel=o[2]); break
                if o[0] == 'absorbed':
                    out.update(outcome='absorbed', why='item'); break
                if o[0] == 'budget':
                    out.update(outcome='budget', why=o[1]); break
                _, nxt, res = o
                rec['next'] = 'I' if nxt == c else 'H'
                path.append(node)
                if nxt in path:          # hash-consed: the same node again -> the deterministic recursion repeats forever
                    out.update(outcome='budget', why='cycle', cycle=len(path) - path.index(nxt)); break
                if level >= b['levels']:
                    out.update(outcome='budget', why='levels'); break
                level += 1; node = nxt
        except Budget as e:
            out.update(outcome='budget', why=str(e))
        out['nodes'] = len(st.L)
    return out


def runs_of(t, poscap=POSCAP):
    """[(path, y string)] of the planted positions of the term string t (capped as I9)"""
    st = Store()
    term = st.parse(t)
    return [(p, st.show(s, 60)) for p, s in capped(positions(st, term), poscap)]


def census(terms, poscap=POSCAP, fh=None):
    """deep_trace over [(tid, term)] x planted positions; returns the records (also written as jsonl to fh)"""
    recs = []
    for tid, t in terms:
        for path, ys in runs_of(t, poscap):
            r = deep_trace(t, path)
            r.update(tid=tid, path=path, y=ys)
            if fh is not None: fh.write(json.dumps(r) + '\n')
            else: recs.append(r)
    return recs


def outcome_counts(recs):
    return dict(sorted(Counter((r['outcome'], r['levels']) for r in recs).items()))


# ---- the monotonicity harness ----------------------------------------------------------------------------------

def value(rec, m):
    v = rec.get(m)
    if m == 'shape': return SHAPE_RANK.get(v)
    return v


def level_sequences(recs, m):
    """per run, the measure m along consecutive levels that have an item (runs with >= 2 such levels)"""
    seqs = []
    for r in recs:
        s = [value(x, m) for x in r['per_level'] if 'shape' in x]
        if len(s) >= 2: seqs.append((r, s))
    return seqs


def monotonicity(seqs):
    """seqs: [(tag, [v_1, v_2, ..])]; counts transitions v_l -> v_{l+1}: dec / eq / inc; strict = every one dec"""
    dec = eq = inc = 0; ex_eq, ex_inc = [], []
    for tag, s in seqs:
        for l, (u, v) in enumerate(zip(s, s[1:]), 1):
            if v < u: dec += 1
            elif v == u:
                eq += 1
                if len(ex_eq) < 3: ex_eq.append((tag, l, u, v))
            else:
                inc += 1
                if len(ex_inc) < 3: ex_inc.append((tag, l, u, v))
    return dict(transitions=dec + eq + inc, dec=dec, eq=eq, inc=inc, strict=(eq + inc == 0),
                never_increases=(inc == 0), ex_eq=ex_eq, ex_inc=ex_inc)


MEASURES = ('shape', 'size', 'copies', 'depth', 'node_size')


# ---- term lists ------------------------------------------------------------------------------------------------

def all_terms(n):
    """every S-term with exactly n leaves, in the canonical order (left subtree size ascending)"""
    memo = {1: ['S']}

    def go(k):
        if k not in memo:
            memo[k] = [l + ' ' + ('(' + r + ')' if r != 'S' else 'S') for j in range(1, k) for l in go(j) for r in go(k - j)]
        return memo[k]
    return go(n)


def head_divergent(t):
    st = Store()
    return run(st, st.parse(t), S)['stop'] == 'cap'


def small_terms(count=20, max_leaves=9):
    out = []
    for n in range(1, max_leaves + 1):
        for t in all_terms(n):
            if head_divergent(t):
                out.append(('s%d' % len(out), t))
                if len(out) == count: return out
    return out


def load(kind, path):
    import re
    if kind == 'h8': return [(l.split('\t')[0], l.split('\t')[2].strip()) for l in open(path)]
    if kind == 'rnd': return [(l.split('\t')[0], l.split('\t')[1].strip()) for l in open(path)]
    if kind == 'a3':
        return [('a3_%d' % i, re.sub(r'\bv[1-9][0-9]*\b', 'v1', l.split('\t')[1].strip()))
                for i, l in enumerate(open(path)) if l.startswith('not-tower')]
    raise ValueError(kind)


# ---- the summary -----------------------------------------------------------------------------------------------

def summarise(sets):
    """sets: [(name, records)] -> the report text"""
    W = []; p = W.append
    allrecs = []
    p('# outcome per set (runs = (term, planted position) pairs; canonical path; caps: %d head steps per head run, '
      '<= %d levels, <= %d settle runs, <= %d live nodes)' % (N_HEAD, MAX_LEVELS, SETTLE_RUNS, MAX_NODES))
    p('%-5s %6s %6s %12s %9s %7s  %s' % ('set', 'terms', 'runs', 'hnf-exposure', 'absorbed', 'budget',
                                         'budget reasons'))
    for name, recs in sets:
        c = Counter(r['outcome'] for r in recs); why = Counter(r['why'] for r in recs if r['outcome'] == 'budget')
        p('%-5s %6d %6d %12d %9d %7d  %s' % (name, len({r['tid'] for r in recs}), len(recs), c['nf'], c['absorbed'],
                                           c['budget'], dict(why.most_common())))
        allrecs += recs
    p('')
    p('# level distribution: outcome x levels (levels = the level at which the outcome was decided)')
    for name, recs in sets + [('all', allrecs)]:
        p('## %s' % name)
        for oc in ('nf', 'absorbed', 'budget'):
            d = Counter(r['levels'] for r in recs if r['outcome'] == oc)
            p('  %-12s %s' % ({'nf': 'hnf-exposure'}.get(oc, oc), ' '.join('L%d:%d' % (l, d[l]) for l in sorted(d))))
        d = Counter(r['why'] for r in recs if r['outcome'] == 'absorbed')
        p('  absorbed where: %s (run = no carrying item in the level\'s head run; item = the item\'s settle absorbed)'
          % dict(d))
    p('')
    p('# hnf-exposure shape (the exposed Y\'s parent at the node where the carrying path settles) and peel '
      '(hnf peels below the item)')
    for name, recs in sets + [('all', allrecs)]:
        nf = [r for r in recs if r['outcome'] == 'nf']
        p('  %-4s shape %s  peel %s' % (name, dict(Counter(r['shape'] for r in nf).most_common()),
                                       dict(sorted(Counter(r['peel'] for r in nf).items()))))
    p('')
    p('# level transitions: kind of u_{l+1} (I = the item itself head-divergent, H = a carrying hnf argument of it)')
    for name, recs in sets + [('all', allrecs)]:
        p('  %-4s %s' % (name, dict(Counter(x['next'] for r in recs for x in r['per_level'] if 'next' in x))))
    p('')
    p('# item shape at each level (all sets): level -> shape counts')
    by = {}
    for r in allrecs:
        for x in r['per_level']:
            if 'shape' in x: by.setdefault(x['level'], Counter())[x['shape']] += 1
    for l in sorted(by): p('  L%d %s' % (l, dict(by[l].most_common())))
    p('')
    p('# candidate level-to-level measures on the items c_l (consecutive levels with an item; dec = strict decrease)')
    for name, recs in sets + [('all', allrecs)]:
        p('## %s' % name)
        for m in MEASURES:
            mo = monotonicity([('%s/%s' % (r['tid'], r['path']), s) for r, s in level_sequences(recs, m)])
            p('  %-9s transitions %6d  dec %6d  eq %6d  inc %6d  strict=%s never_increases=%s' % (
                m, mo['transitions'], mo['dec'], mo['eq'], mo['inc'], mo['strict'], mo['never_increases']))
            if name == 'all':
                for e in mo['ex_inc'][:2]: p('      inc e.g. %s level %d: %s -> %s' % e)
                for e in mo['ex_eq'][:1]: p('      eq  e.g. %s level %d: %s -> %s' % e)
    p('')
    p('# budget runs characterised (all sets)')
    bud = [r for r in allrecs if r['outcome'] == 'budget']
    p('  reasons x levels: %s' % dict(sorted(Counter((r['why'], r['levels']) for r in bud).items())))
    p('  cycle lengths: %s' % dict(sorted(Counter(r['cycle'] for r in bud if r['why'] == 'cycle').items())))
    p('  last item shape: %s' %dict(Counter(r['per_level'][-1].get('shape') for r in bud).most_common()))
    sz = sorted(r['per_level'][-1].get('size', 0) for r in bud)
    if sz: p('  last item size: min %d median %d max %d' % (sz[0], sz[len(sz) // 2], sz[-1]))
    lv = [r for r in bud if r['why'] == 'levels']
    for r in lv[:3]:
        p('  e.g. %s %s y=%s sizes %s shapes %s copies %s' % (
            r['tid'], r['path'], r['y'], [x.get('size') for x in r['per_level']],
            [x.get('shape') for x in r['per_level']], [x.get('copies') for x in r['per_level']]))
    return '\n'.join(W)


def main(argv):
    cmd = argv[1]
    if cmd == 'run':
        kind, path, start, count, out = argv[2], argv[3], int(argv[4]), int(argv[5]), argv[6]
        assert count <= 200
        t0 = time.time()
        with open(out, 'a') as fh:
            census(load(kind, path)[start:start + count], fh=fh)
        print('done %s %d %d time %.1f s peak RSS %.0f MB' % (kind, start, count, time.time() - t0,
                                                             resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
    elif cmd == 'summary':
        sets = []
        for a in argv[2:]:
            name, path = a.split('=', 1)
            sets.append((name, [json.loads(l) for l in open(path)]))
        print(summarise(sets))
    elif cmd == 'gen':
        n, out = int(argv[2]), argv[3]; k = 0
        with open(out, 'w') as fh:
            for m in range(1, n + 1):
                for t in all_terms(m):
                    if head_divergent(t): fh.write('%d\t%d\t%s\n' % (k, m, t)); k += 1
        print('head-divergent terms <= %d leaves: %d' % (n, k))
    elif cmd == 'small':
        recs = census(small_terms(), poscap=10 ** 9)
        print(len(recs), outcome_counts(recs))
    elif cmd == 'trace':
        print(json.dumps(deep_trace(argv[2], argv[3]), indent=1))
    else:
        raise SystemExit('unknown command %r' % cmd)


if __name__ == '__main__':
    main(sys.argv)
