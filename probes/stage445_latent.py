# Stage 445: the latent probe -- the latent prune and the certification search of Universality/Latent.lean, run on
# the 1,815 level-cap runs J10 left undecided (probes/prototypes/stage445/j10_und.tsv), plus a four-way classifier.
#
# Marked terms are hash-consed Store nodes (stage444_deep.Store) in which the atom Y is a HOLE (a copy of an inert
# subterm).  A hole is APPLIED when it is the head of a spine with >= 1 argument (not counted by Store.UA).
#   latent(st, u)       mirrors Latent.lean `latent` = `latentAt 0` EXACTLY: a hole is allowed as the head of a spine
#                       with >= 1 argument (k >= 1), as the 1st argument of an S-spine that reaches >= 3 arguments
#                       (slotOK: S needs k >= 2) or as the 2nd (S a needs k >= 1); every other argument must be a
#                       non-hole latent term on its own (k = 0).  Memoised on the DAG; only the atoms S and Y occur.
#   certify(st, u, budget)  -> node | None.  Phase 1, the development of `latent_certified` (innermost first): fire
#                       the first S-redex S a b c with an unapplied hole in a or b, arguments before the redex
#                       itself (so a3 is certified before it is copied); <= budget contractions, success when no
#                       unapplied hole is left (a context in which every hole is applied: twin_certified_joinable).
#                       Phase 2 (search=True, when phase 1 stalls or runs out): breadth-first over ALL marked
#                       S-steps at any position (CStep) that touch an unapplied hole, <= budget states.
#                       Every step is a marked step (head S, holes never inspected): sound for C32 branch (a).
#   classify(term, pos) -> (verdict, level):
#       'latent'    some level node u_l (l = 1 is the marked term; first l that holds) satisfies latent;
#       'certified' certify (phase 1 on every level node, phase 2 on levels 1-2) finds an applied-hole context;
#       'exposed'   the J10 bounded whole-peel-tree search (j10_bfs) finds a branch settling to a node with Y as a
#                   direct argument.  STAGE 444 MEANING: this is hnf-exposure, an upper bound on literal normal-form
#                   exposure (the other arguments on the peeled path are not normalised);
#       'hard'      none of the above within the bounds.
#   Bounds (defaults): levels 40 (canonical path, as J10), 3,000 head steps per head run (stage444 N_HEAD),
#   certify 400 contractions / 400 states, exposure search: <= 120 explored nodes, <= 4 permanent items per node,
#   <= 40 settle runs per item, <= 40 levels, nodes with no live copy pruned as dead leaves (J10); store cap 200,000
#   nodes (a term that overflows it is skipped: verdict 'hard', level 'nodes'); one fresh Store per item (reset).
# classify's second element: 'latent' / 'certified' = the level l (1-based) of the node that satisfies latent / was
# certified; 'exposed' = 1 (the search starts at the root and does not record the depth); 'hard' = the number of level
# nodes tried (or 'nodes' when the store cap was hit).  A latent/certified verdict at level l > 1 certifies the
# level-l node; the link from that node back to the root term goes through the peel (the Stage 444 argument) and is
# ASSUMED here, not proved.
# Precedence is the order above; later tests run only if earlier ones fail (so 'exposed' does not record whether the
# run was also certifiable: J10 found 4 of 330 live terms with both).
#
# Usage (single process; run every chunk of <= 200 rows under memguard):
#   python3 probes/stage445_latent.py census LIST START COUNT OUT [CHUNKLOG]   -> jsonl rows appended to OUT
#   python3 probes/stage445_latent.py summary OUT... -- J10_HARD                -> the table of stage445_latent.out
# LIST rows are `set<TAB>tid<TAB>path` (j10_und.tsv); terms come from the committed prototypes/stage445/j10_terms.tsv
# (CCP_TERMS_DIR=<dir> overrides with the Stage 444 data files h8_nohnf11.tsv, i9_rnd14.tsv, a3_terms.txt).
import sys, os, json, time, gc, resource
from collections import deque, Counter
import stage444_deep as D
from stage444_deep import Store, run, absorbed, first_item, settle, measures, at, replace_at, Budget, Y, S, NATOMS

HERE = os.path.dirname(os.path.abspath(__file__))
TERMS_FILE = os.path.join(HERE, 'prototypes', 'stage445', 'j10_terms.tsv')
TERMS_DIR = os.environ.get('CCP_TERMS_DIR')   # override: read the three Stage 444 data files from this directory


# ---- latent (the Boolean twin of Latent.lean) ------------------------------------------------------------------

def _slot_ok(st, k, f):
    if f == S: return k >= 2
    if f >= NATOMS and st.L[f] == S: return k >= 1
    return False


def latent(st, u):
    """Latent.lean `latent`: every hole is applied, or the 1st/2nd argument of an S-spine with >= 3 arguments"""
    memo = {}

    def at_k(k, c):
        if c == Y: return k >= 1
        if c < NATOMS: return True
        key = (k, c)
        r = memo.get(key)
        if r is None:
            f, x = st.L[c], st.R[c]
            if x == Y: r = at_k(k + 1, f) and _slot_ok(st, k, f)
            else: r = at_k(k + 1, f) and at_k(0, x)
            memo[key] = r
        return r
    with D._deep():
        return at_k(0, u)


# ---- certify -------------------------------------------------------------------------------------------------

def _step(st, u, dead):
    """the first (innermost, left to right) marked contraction S a b c with an unapplied hole in a or b, or None"""
    if u < NATOMS or not st.UA[u] or u in dead: return None
    h, a = st.spine(u); args = a[::-1]
    for i, w in enumerate(args):
        r = _step(st, w, dead)
        if r is not None:
            new = h
            for j, w2 in enumerate(args): new = st.app(new, r if j == i else w2)
            return new
    if h == S and len(args) >= 3 and (st.UA[args[0]] or st.UA[args[1]]):
        new = st.app(st.app(args[0], args[2]), st.app(args[1], args[2]))
        for w in args[3:]: new = st.app(new, w)
        return new
    dead.add(u)
    return None


def _redexes(st, u):
    """every S-redex node S a b c in the unapplied-hole part of u"""
    seen, out, stack = set(), [], [u]
    while stack:
        x = stack.pop()
        if x < NATOMS or x in seen or not st.UA[x]: continue
        seen.add(x)
        m = st.L[x]
        if m >= NATOMS and st.L[m] >= NATOMS and st.L[st.L[m]] == S: out.append(x)
        stack.append(st.L[x]); stack.append(st.R[x])
    return out


def _subst(st, u, n, r, memo):
    if u == n: return r
    if u < NATOMS or not st.UA[u]: return u
    v = memo.get(u)
    if v is None:
        v = st.app(_subst(st, st.L[u], n, r, memo), _subst(st, st.R[u], n, r, memo)); memo[u] = v
    return v


def certify(st, u, budget, search=True, dead=None):
    """a node reachable from u by marked S-steps in which every hole is applied, or None (see the module header)"""
    dead = set() if dead is None else dead
    with D._deep():
        try:
            c = u
            for _ in range(budget):
                if not st.UA[c]: return c
                nxt = _step(st, c, dead)
                if nxt is None: break
                c = nxt
            if not st.UA[c]: return c
            if not search: return None
            seen, q = {u}, deque([u])
            while q and len(seen) <= budget:
                x = q.popleft()
                for n in _redexes(st, x):
                    m = st.L[n]; a3 = st.R[n]; a2 = st.R[m]; a1 = st.R[st.L[m]]
                    y = _subst(st, x, n, st.app(st.app(a1, a3), st.app(a2, a3)), {})
                    if not st.UA[y]: return y
                    if y not in seen: seen.add(y); q.append(y)
        except (Budget, RecursionError):
            return None
    return None


# ---- the canonical path and the exposure search (copied from J10: j10_lib.trace_nodes, j10_live.counts, j10_bfs) --

def trace_nodes(t, pos, levels=40, nodes=200_000):
    """the Stage 444 canonical peel recursion, recording the level nodes U (U[0] = the marked term)"""
    st = Store(nodes)
    out = dict(outcome=None, levels=0, why=None, U=[], y=None)
    with D._deep():
        term = st.parse(t); sub = at(st, term, pos); node = replace_at(st, term, pos, Y)
        out['y'] = sub
        try:
            res = run(st, node, sub); level = 1; path = []
            while True:
                out['U'].append(node); out['levels'] = level
                if absorbed(res): out.update(outcome='absorbed', why='run'); break
                it = first_item(res)
                if it is None or it[0] == 'late': out.update(outcome='budget', why='held' if it is None else 'late'); break
                c = it[3]
                o = settle(st, c, sub, dict(runs=0, steps=0))
                if o[0] == 'nf': out.update(outcome='nf'); break
                if o[0] == 'absorbed': out.update(outcome='absorbed', why='item'); break
                if o[0] == 'budget': out.update(outcome='budget', why=o[1]); break
                _, nxt, res = o
                path.append(node)
                if nxt in path: out.update(outcome='budget', why='cycle'); break
                if level >= levels: out.update(outcome='budget', why='levels'); break
                level += 1; node = nxt
        except Budget as e:
            out.update(outcome='budget', why=str(e))
    return st, out


def live_copies(st, u):
    """unapplied copies that are NOT the 1st/2nd argument of an S-spine with >= 3 arguments (J10 j10_live.counts)"""
    memo, stack = {}, [u]
    while stack:
        x = stack[-1]
        if x in memo: stack.pop(); continue
        if x < NATOMS or not st.UA[x]: memo[x] = 0; stack.pop(); continue
        h, a = st.spine(x); args = a[::-1]
        todo = [z for z in args if z >= NATOMS and z not in memo]
        if todo: stack.extend(todo); continue
        n = len(args); lv = 0
        for i, z in enumerate(args):
            if z == Y:
                if not (h == S and n >= 3 and i < 2): lv += 1
            elif z >= NATOMS: lv += memo[z]
        memo[x] = min(lv, 1 << 40); stack.pop()
    return memo[u] if u >= NATOMS else (1 if u == Y else 0)


def _items(res, imax):
    Ls = res['Ls']; n = len(Ls)
    SM = [1 << 60] * (n + 1)
    for k in range(n - 1, -1, -1): SM[k] = min(SM[k + 1], Ls[k])
    out = []
    for kc, i, node in res['created']:
        if SM[kc + 1] >= i + 4 and kc <= n // 2:
            out.append(node)
            if len(out) >= imax: break
    return out


def _settle_all(st, u, yreal, ctx, deeper, settle_runs):
    if u == Y: return True
    if not st.UA[u] or live_copies(st, u) == 0: return False
    ctx['runs'] += 1
    if ctx['runs'] > settle_runs: return False
    res = run(st, u, yreal)
    if res['stop'] == 'cap':
        if not absorbed(res): deeper.append(u)
        return False
    if res['stop'] == 'Ybare': return True
    for a in reversed(res['stk']):
        if st.UA[a] and _settle_all(st, a, yreal, ctx, deeper, settle_runs): return True
    return False


def exposure_search(st, root, yreal, nodes_max=120, imax=4, levels=40, settle_runs=40):
    """True when some branch of the whole peel tree below root exposes Y at a node (hnf-exposure, Stage 444 meaning)"""
    with D._deep():
        q = deque([(root, 1)]); seen = {root}; explored = 0
        try:
            while q:
                u, lev = q.popleft(); explored += 1
                if explored > nodes_max: return False
                if live_copies(st, u) == 0: continue
                res = run(st, u, yreal)
                if absorbed(res): continue
                for c in _items(res, imax):
                    deeper = []
                    if _settle_all(st, c, yreal, dict(runs=0), deeper, settle_runs): return True
                    for d in deeper:
                        if d not in seen and lev < levels: seen.add(d); q.append((d, lev + 1))
        except (Budget, RecursionError):
            return False
    return False


# ---- classify ------------------------------------------------------------------------------------------------

def classify(term, pos, levels=40, cert_steps=400, bfs_nodes=120, max_nodes=200_000):
    st, o = trace_nodes(term, pos, levels, max_nodes)
    U = o['U']
    if not U: return 'hard', 'nodes'
    for l, u in enumerate(U, 1):
        if latent(st, u): return 'latent', l
    dead = set()
    for l, u in enumerate(U, 1):
        if certify(st, u, cert_steps, search=(l <= 2), dead=dead) is not None: return 'certified', l
    if exposure_search(st, U[0], o['y'], nodes_max=bfs_nodes): return 'exposed', 1
    return 'hard', len(U)


# ---- census / summary ------------------------------------------------------------------------------------------

def load_terms():
    """tid -> term string: the committed j10_terms.tsv (tid TAB term, a3 names normalised v<N> -> v1), or, when
    CCP_TERMS_DIR is set, the three Stage 444 data files in that directory"""
    T = {}
    if TERMS_DIR:
        for kind, f in (('h8', 'h8_nohnf11.tsv'), ('rnd', 'i9_rnd14.tsv'), ('a3', 'a3_terms.txt')):
            for tid, t in D.load(kind, os.path.join(TERMS_DIR, f)): T[tid] = t
    else:
        for l in open(TERMS_FILE):
            tid, t = l.rstrip('\n').split('\t'); T[tid] = t
    return T


def census(lst, start, count, outf, chunklog=None):
    assert count <= 200
    T = load_terms()
    rows = [l.rstrip('\n').split('\t') for l in open(lst)][start:start + count]
    t0 = time.time()
    with open(outf, 'a') as fh:
        for row in rows:
            s, tid, path = row[:3]; t1 = time.time()
            v, lev = classify(T[tid], path)
            fh.write(json.dumps(dict(set=s, tid=tid, path=path, verdict=v, level=lev, sec=round(time.time() - t1, 2))) + '\n')
            fh.flush(); gc.collect()
    msg = 'chunk %d+%d time %.1f s peak RSS %.0f MB' % (start, count, time.time() - t0,
                                                        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)
    print(msg)
    if chunklog:
        with open(chunklog, 'a') as fh: fh.write(msg + '\n')


def summary(files, hard_file):
    R = {}
    for f in files:
        for l in open(f):
            r = json.loads(l); R[(r['set'], r['tid'], r['path'])] = r
    V = Counter(r['verdict'] for r in R.values())
    print('runs', len(R), 'terms', len({(k[0], k[1]) for k in R}))
    print('| verdict | runs | terms |\n|---|---|---|')
    for v in ('latent', 'certified', 'exposed', 'hard'):
        print('| %s | %d | %d |' % (v, V[v], len({(k[0], k[1]) for k, r in R.items() if r['verdict'] == v})))
    print('latent level', sorted(Counter(r['level'] for r in R.values() if r['verdict'] == 'latent').items()))
    print('certified level', sorted(Counter(r['level'] for r in R.values() if r['verdict'] == 'certified').items()))
    hard = {k for k, r in R.items() if r['verdict'] == 'hard'}
    j10 = {tuple(l.rstrip('\n').split('\t')[:3]) for l in open(hard_file)}
    print('J10 hard rows', len(j10), 'ours', len(hard), 'both', len(hard & j10))
    print('J10 hard rows now not hard:', sorted((k, R[k]['verdict'], R[k]['level']) for k in j10 - hard if k in R))
    extra = sorted(hard - j10)
    print('hard rows not in J10 hard:', len(extra), 'first 8:', extra[:8])
    bt = {}
    for k, r in R.items(): bt.setdefault(k[:2], []).append(r['verdict'])
    jt = {k[:2] for k in j10}
    print('term level (a term = its runs): some run hard %d; every run hard %d'
          % (sum('hard' in v for v in bt.values()), sum(set(v) == {'hard'} for v in bt.values())))
    print('J10 hard terms (one representative run each) %d; every run hard in ours %d; some run decided in ours %d'
          % (len(jt), sum(set(bt[t]) == {'hard'} for t in jt), sum(set(bt[t]) != {'hard'} for t in jt)))
    print('extra hard rows in terms that have a decided run:', sum(set(bt[k[:2]]) != {'hard'} for k in extra),
          '; in J10 hard terms:', sum(k[:2] in jt for k in extra))
    print('slowest rows', sorted(((r['sec'], k) for k, r in R.items()), reverse=True)[:5])


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'census':
        census(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6] if len(sys.argv) > 6 else None)
    elif cmd == 'summary':
        i = sys.argv.index('--'); summary(sys.argv[2:i], sys.argv[i + 1])
