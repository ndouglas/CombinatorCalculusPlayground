# Stage 437: head-cycle template certificates -- a generic, decidable NoHnf rule (the Python twin and the search).
# A template is (core, tows): core an S-headed symbolic term (nested tuples ('app', f, x)) over the atom 'S', shape
# holes 'x<n>' and tower holes 't<n>' (one index space: the number is the Lean var index); tows maps each tower hole to
# its (layer f, base b), which may mention other holes.  Instances are by COHERENCE: a valuation rho is coherent when
# rho h = (app (rho f))^[k] (rho b) for some k >= 2 for every tower entry; instances Ts = { apps (rho core) as }.
# check_templates (twin of Lean checkTemplates) runs, for each template, a work-list of symbolic states (term, hole
# table): head S with >= 3 args -> one head step; head a tower hole -> the split k = 2 (h := f (f b)) / k = k' + 1
# (h := f h', h' fresh over (f, b)); after >= 1 step the state is matched against every template (prefix form).  The
# matcher binds EVERY hole once per match (a repeated tower hole must match the same source subterm, also inside the
# layers of another tower) -- the spike's matcher did not, which is unsound.  witness(t) is eKind's data
# {Ts, N, n0, i, m}: t head-reduces in n0 steps to a spine whose m-argument prefix is an instance of Ts[i].
# check_cert / search are COPIES of Stage 436's check_cert / _search with the per-rule kind guard (the unfold rules
# need only the W-atom side's sKind) and the rules ('ehnfVsDiv', w), ('epeel', i, c, wl, wr).  No engine-shape or
# atom shortcuts: every NoHnf witness is a template certificate.  Ported from the 2026-12-03 scratch spike
# (tmpl_lib.py extractor / checker / matcher, tmpl2_run.py search, survey family_key as the tower-regularity filter).
# Routes of certify_templates, in order: shift (q >= 3), direct ((wbase_left, v3), the W-atom pair), closed (Stage
# 439: (wbase_left, wbase_right1), W(1, y, Z') stated as the closed term S S c y v1 -- no W-atom, no unfold rule, no
# height alternative; Lean Layer2Slots.ofWCertClosed), layers, wlayers, closedE (Stage 441, LAST: the closed pair under
# stage441_unfold.check_cert_e -- an atom-kind table [eng, eng], engine unfolding ('unfoldEL', c) / ('unfoldER', c),
# fuel FUEL_E; Lean Layer2Slots.ofCertE).  closed runs only after direct fails; closedE runs once in
# certify_templates, only after BOTH passes of the chain (without and with the Stage 440 ctx fallback) certified
# nothing, so every y an earlier stage certified keeps its route and certificate.
# Usage: python3 probes/stage437_templates.py                    -> summary (committed as probes/stage437_templates.out)
#        python3 probes/stage437_templates.py census N           -> y-census through N leaves (class ok:templates)
#        python3 probes/stage437_templates.py census-e N         -> Stage 441: the same census WITHOUT template
#              witnesses (WITNESSES[0] = False: raw_witness returns None, so no ehnfVsDiv / epeel rule arises and
#              certify_templates skips its ctx pass); class ok:templates then means a certificate route incl. closedE
#        python3 probes/stage437_templates.py rerun567 START [LIST [OUT]]
#              -> one chunk of <= 50 of the 567 y uncovered by Stage 436, appended to OUT (default
#                 probes/stage437_rerun567.jsonl; 'i' = the index in LIST; for another LIST, 'i437' = the y's index in
#                 probes/stage437_rerun567.jsonl when it is there; witnesses carry 'mode', the accepted extractor mode)
#                 (LIST: lines 'kind n q y' or one y per line; default: probes/stage437_list567.txt, the committed list in
#                 the jsonl's 'i' order; LIST 'recompute': certify2 over terms(n), n <= 12, slow).  Stage 438:
#                 rerun567 START probes/stage438_list235.txt probes/stage438_rerun235.jsonl (START 0, 50, .., 200)
#                 re-runs the 235 y Stage 437 left uncovered under the share mode.  Stage 439:
#                 rerun567 START probes/stage439_list224.txt probes/stage439_rerun224.jsonl (START 0, 50, .., 200;
#                 the list = the 'fail' rows of probes/stage438_rerun235.jsonl in order) re-runs the 224 y Stage 438
#                 left uncovered under the closed route; ok rows with a single route certificate (direct / closed /
#                 wlayers) carry 'cdepth' and 'tags' (its depth and sorted rule tags)
#        python3 probes/stage437_templates.py share-summary
#              -> the Stage 438 summary of probes/stage438_rerun235.jsonl (committed as probes/stage438_share.out;
#                 the committed .out also carries a hand-written addendum beyond the printed summary: the RUN and
#                 CAP paragraphs, and the census 12 block's heading and closing totals / summary lines -- its n=
#                 lines are raw `census 12` output)
#        python3 probes/stage437_templates.py closed-summary
#              -> the Stage 439 summary of probes/stage439_rerun224.jsonl (committed as probes/stage439_closed.out)
#        python3 probes/stage437_templates.py emit-examples PATH [--prefix P] [YS...]
#              -> the Lean instance file (default: the three Y_TEMPLATES; declarations P00, P01, .., default P = yT).
#                 The committed CombinatorCalculusPlayground/Universality/Sawtooth2Templates.lean was emitted with
#                 FOUR y: the three Y_TEMPLATES followed by 'S S (S (S S) (S S S S) S S S)' (the heaviest-witness
#                 spot-check, yT03; notes §30 gives the command) — a bare emit-examples regenerates only the three.
#                 Stage 438: CombinatorCalculusPlayground/Universality/Sawtooth2Shared.lean was emitted with
#                 --prefix yS and the 11 class-E y of probes/stage438_rerun235.jsonl, in i437 order 20, 22, 86, 92,
#                 109, 203, 235, 237, 266, 267, 268 (yS00 .. yS10):
#                   'S S (S (S S S) S) (S (S S) S S)' 'S S (S (S S S)) S (S (S S) S S)'
#                   'S S (S (S S S)) (S S (S (S S))) S' 'S (S S (S (S S S))) (S (S S) S) S'
#                   'S S (S (S S S) S (S (S S)))' 'S S (S S (S (S S S) S (S (S S))))'
#                   'S S (S (S S) S (S S S (S (S S))))' 'S S (S S S (S (S S)) (S (S (S S))))'
#                   'S S (S (S S (S S S)) S (S (S S)))' 'S S (S (S S (S S) S) S (S (S S)))'
#                   'S S (S (S S S S S) S (S (S S)))'
#                 then the header comment edited (Stage 438 / share mode) and the mutant eKind example appended
#                 by hand (yS02w0 with N - 1); Stage 440 ascribed that mutant's witness ( : TemplateWitness), the slot
#                 now being EWitness.
#                 Stage 439: CombinatorCalculusPlayground/Universality/Sawtooth2Closed.lean was emitted with
#                 --prefix yC and four closed-route y of probes/stage439_rerun224.jsonl, in i437 order 202, 204, 35,
#                 103 (yC00 .. yC03; 103 = the heaviest witness of the 41):
#                   'S S (S S (S S (S (S (S S)) (S S))))' 'S S (S S (S (S S S) S (S S S)))'
#                   'S S (S S (S S)) (S S) (S (S S) S)' 'S (S (S S S S S) S) (S (S S)) S'
#                 then the header comment edited (Stage 439 / closed route) and the mutant checkCert example
#                 appended by hand (yC00cert with its leaf hnfVsDiv -> arity).
#                 Stage 440: emit-examples PATH --ewitness [--prefix P] [YS...] sets EWITNESS: every witness renders as
#                 a Lean EWitness literal, (.plain ⟨…⟩) or (.ctx ⟨…⟩), its def typed EWitness (without the flag the
#                 output is byte-identical to Stage 439's; a ctx witness then raises).
#                 Stage 440: CombinatorCalculusPlayground/Universality/Sawtooth2Ctx.lean was emitted with --ewitness
#                 --prefix yX and four y: y[13] of stage437_rerun567.jsonl, then rows i 69 (the smallest total witness
#                 size, 363 nodes) and i 87 (tied at 363; the second in row order) and the largest (i 80) of
#                 probes/stage440_rerun183.jsonl (yX00 .. yX03):
#                   'S (S (S (S S))) S (S (S (S (S S) S)))' 'S S (S S (S (S S) S (S (S S)) S))'
#                   'S S (S S (S (S S) S (S (S S))) S)' 'S S (S S S (S (S S)) (S (S S) S))'
#                 then the header comment edited, the mutant eKind example appended by hand (yX00w0 with template 1
#                 dropped) and the largest y's declarations (that yX03) removed by hand (build memory, 8.7 GB).
#                 Fix wave: re-emitted with the fourth y replaced by row i 0 of stage440_rerun183.jsonl (one 6-template
#                 ctx witness, 946 nodes, N = 44), i.e. --ewitness --prefix yX and
#                   'S (S (S (S S))) S (S (S (S (S S) S)))' 'S S (S S (S (S S) S (S (S S)) S))'
#                   'S S (S S (S (S S) S (S (S S))) S)' 'S S (S (S S S) S) (S (S S) S)'
#                 (yX00 .. yX02 byte-identical to the committed blocks), its yX03 block appended by hand, and the
#                 mutant's positive control (the intact yX00w0, isSome) appended by hand.
# Stage 440 hooks: raw_witness falls back to stage440_ctx.raw_witness_c (context towers, Universality/
# TemplatesCtx.lean) ONLY on a not-tower-regular side (STATS['ctx-witness']; every other side keeps its Stage 437-439
# witness), and certify_templates uses it only in a second pass when the chain without it certifies nothing (every
# y Stages 437-439 certified keeps its route and certificate; CTX_FALLBACK); e_kind / minimise_witness dispatch on
# w['kind'] == 'ctx'; wit_summary adds 'kind' for ctx witnesses only; reset_caches also resets the context checker's
# memo.  The plain extractor's window patterns (_to_pat_h / _window_h) refuse, by _TooBig, a height row or skeleton
# tree beyond TEMPLATE_CAP: such a candidate was refused anyway (name_towers / share_template count tree nodes), but
# building it on a duplicating trace took > 12 GB.
# Stage 441 hooks: route closedE (above); check_cert refuses ('unfoldEL', c) / ('unfoldER', c) (Lean checkCert: false);
# lean_cert renders (.unfoldEL c) / (.unfoldER c); example_decls renders closedE through Layer2Slots.ofCertE;
# witnesses_of / minimise_cert / _cert_children (cert_depth, cert_tags) learn the two rules; rerun567's closedE rows
# carry 'eunf' (engine unfolds) and 'eunf_branch' (the most on one branch); WITNESSES (census-e); run as a script,
# the module aliases itself as stage437_templates so stage440_ctx / stage441_unfold share its state.  Stage 441:
# rerun567 0 probes/stage441_list15.txt probes/stage441_rerun15.jsonl re-runs the 15 y Stage 440 left uncovered.
# Stage 441: CombinatorCalculusPlayground/Universality/Sawtooth2Unfold.lean was emitted with --prefix yU (no
# --ewitness: every certificate is witness-free, so no witness is rendered and the flag changes nothing) and the 15
# lines of probes/stage441_list15.txt, in that order (yU00 .. yU14 = i437 71, 72, 73, 74, 80, 81, 82, 83, 107, 108,
# 140, 161, 293, 341, 432), i.e. emit-examples PATH --prefix yU "$(sed -n 1p ...)" ... "$(sed -n 15p ...)"; then the
# header comment edited (Stage 441 / route closedE) and two mutant checkCertE examples appended by hand (yU00cert
# with its first leaf hnfVsDiv -> arity; the intact yU00cert at fuel 9, one below its depth 10).
import os, sys, collections, json, random, signal, time, resource
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage435_wbase as W
import stage436_shiftat as S6
from stage417_decreasing import parse
from stage431_engine import lean_literal

sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))

A = C.sym_app
CERT_FUEL = C.CERT_FUEL     # Lean checkCert depth (7)
TMPL_N = 80                 # step bound of the extraction-time closure check
MAX_BRANCH = 256            # Lean checkTemplates branch cap
EXTRACT_STEPS = 1200        # trace length of the extractor (window [steps/2, 3 steps/4], lookahead steps/4)
ENTRY_LIMIT = 900           # symbolic head steps searched for the entry state n0
MAX_TEMPLATES = 120         # candidate sets larger than this are skipped; Stage 438: 80 -> 120, the four q = 4
                            # class-E y have 84-core windows
TEMPLATE_CAP = 20000        # nodes of one named template (guards DAG blow-up)
REG_STEPS = 1200            # tower-regularity filter (the survey's family_key)
LIVE_CAP = 200_000          # live DAG nodes of a trace
STORE_CAP = 1_000_000       # hash-cons store nodes of a trace
HERE = os.path.dirname(os.path.abspath(__file__))
RERUN = os.path.join(HERE, 'stage437_rerun567.jsonl')
LIST567 = os.path.join(HERE, 'stage437_list567.txt')
CHUNK = 50
Y_TIMEOUT = 60

# Step 4's scan: the first three y (terms(n) order, n <= 10) with certify2 not ok and certify3 route 'templates'
# (all q = 2, via the direct W-base pair; the first uncovered 10-leaf y, 'S S (S (S S S) S (S (S S)))', fails:
# its divergent subterms have no closed template set)
Y_TEMPLATES = ['S S (S (S (S S S)) S (S S))', 'S S (S (S (S S)) S (S S) S)', 'S S (S (S (S (S S S))) S S)']

# ---- a local hash-consed store (one per trace; dropped afterwards, so nothing global grows) ----
class Store:
    def __init__(self):
        self.tab, self.node = {}, []

    def atom(self, a):
        k = ('atom', a)
        i = self.tab.get(k)
        if i is None:
            i = self.tab[k] = len(self.node); self.node.append(a)
        return i

    def app(self, f, x):
        k = (f, x)
        i = self.tab.get(k)
        if i is None:
            i = self.tab[k] = len(self.node); self.node.append(k)
        return i

    def apps(self, h, args):
        for a in args:
            h = self.app(h, a)
        return h

    def spine(self, t):
        args = []
        while isinstance(self.node[t], tuple):
            f, x = self.node[t]; args.append(x); t = f
        return t, args[::-1]

    def from_sym(self, t):
        memo, stack = {}, [t]
        while stack:
            u = stack[-1]
            if id(u) in memo:
                stack.pop(); continue
            if not isinstance(u, tuple):
                memo[id(u)] = self.atom(u); stack.pop(); continue
            need = [v for v in (u[1], u[2]) if id(v) not in memo]
            if need:
                stack.extend(need); continue
            memo[id(u)] = self.app(memo[id(u[1])], memo[id(u[2])]); stack.pop()
        return memo[id(t)]

    def live_size(self, t, cap):
        seen, stack = set(), [t]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            if len(seen) > cap:
                return cap + 1
            nd = self.node[u]
            if isinstance(nd, tuple):
                stack.append(nd[0]); stack.append(nd[1])
        return len(seen)

def st_head_step(st, S, t):
    h, a = st.spine(t)
    if h != S or len(a) < 3:
        return None
    x, y, z = a[0], a[1], a[2]
    return st.apps(st.app(st.app(x, z), st.app(y, z)), a[3:])

# ---- hole names ----
def is_hole(a):
    return isinstance(a, str) and len(a) > 1 and a[0] in 'xt' and a[1:].isdigit()

def hole_index(a):
    return int(a[1:])

def atoms_of(t, acc):
    seen, stack = set(), [t]
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            if id(u) in seen:
                continue
            seen.add(id(u)); stack.append(u[1]); stack.append(u[2])
        else:
            acc.add(u)
    return acc

def template_holes(T):
    core, tows = T
    acc = atoms_of(core, set())
    for h, (f, b) in tows.items():
        acc.add(h); atoms_of(f, acc); atoms_of(b, acc)
    return {a for a in acc if is_hole(a)}

def next_index(T):
    hs = template_holes(T)
    return 1 + max((hole_index(h) for h in hs), default=-1)

def subst_atom(t, h, r):
    """t with every atom h replaced by r"""
    memo = {}
    def go(u):
        if not isinstance(u, tuple):
            return r if u == h else u
        k = id(u)
        v = memo.get(k)
        if v is None:
            v = memo[k] = ('app', go(u[1]), go(u[2]))
        return v
    return go(t)

def tsize(t):
    n, stack = 0, [t]
    while stack:
        u = stack.pop(); n += 1
        if isinstance(u, tuple):
            stack.append(u[1]); stack.append(u[2])
    return n

# ---- the matcher (prefix form; every hole bound once per match) ----
def _m(p, s, th, tab, tows):
    if not isinstance(p, tuple):
        if p in tows:                                   # template tower hole
            if p in th:
                if th[p] == s:
                    yield th
                return
            f, b = tows[p]
            for th1 in _mtow(f, b, s, th, tab, tows, 0):
                if p in th1:                            # the hole occurs in its own layer / base (no coherent rho)
                    if th1[p] == s:
                        yield th1
                else:
                    th2 = dict(th1); th2[p] = s
                    yield th2
            return
        if is_hole(p):                                  # shape hole
            if p in th:
                if th[p] == s:
                    yield th
                return
            th2 = dict(th); th2[p] = s
            yield th2
            return
        if p == s:                                      # the literal S
            yield th
        return
    if isinstance(s, tuple):
        for th1 in _m(p[1], s[1], th, tab, tows):
            yield from _m(p[2], s[2], th1, tab, tows)

def _mtow(f, b, s, th, tab, tows, n):
    """peel n >= 0 layers matching f, then: a source tower hole over (f, b) (parameter k h' + n) or, for n >= 2,
    a rest matching b (constant n)"""
    if isinstance(s, tuple):
        for th1 in _m(f, s[1], th, tab, tows):
            yield from _mtow(f, b, s[2], th1, tab, tows, n + 1)
    elif s in tab:
        fh, bh = tab[s]
        for th1 in _m(f, fh, th, tab, tows):
            yield from _m(b, bh, th1, tab, tows)
    if n >= 2:
        yield from _m(b, s, th, tab, tows)

def match_template(T, state, theta=None):
    """(theta', trailing as) when the state (term, hole table) is apps (instance of T's core) as, else None"""
    core, tows = T
    t, tab = state
    ch, cargs = C.sym_spine(core)
    h, a = C.sym_spine(t)
    if ch != 'S' or h != 'S' or len(a) < len(cargs):
        return None
    def go(i, th):
        if i == len(cargs):
            yield th
            return
        for th1 in _m(cargs[i], a[i], th, tab, tows):
            yield from go(i + 1, th1)
    for th in go(0, dict(theta or {})):
        if all(k in th for k in tows):                  # Lean matchT: every tower hole of T bound by the match
            return th, a[len(cargs):]
    return None

# ---- the checker (twin of Lean checkTemplates) ----
def _split(t, tab, nxt, h):
    """k = 2: h := f (f b);  k = k' + 1, k' >= 2: h := f h' with h' fresh over (f, b)"""
    f, b = tab[h]
    out = []
    for r, fresh in ((A(f, A(f, b)), None), (A(f, 't%d' % nxt), 't%d' % nxt)):
        tab2 = {k: (subst_atom(ff, h, r), subst_atom(bb, h, r)) for k, (ff, bb) in tab.items() if k != h}
        if fresh:
            tab2[fresh] = (f, b)
        out.append((subst_atom(t, h, r), tab2, nxt + 1 if fresh else nxt))
    return out

def _match_any(Ts, allowed, t, tab):
    for j in allowed:
        if match_template(Ts[j], (t, tab)) is not None:
            return j
    return None

def closure(Ts, i, N, allowed=None):
    """(ok, info): ok when every instance of Ts[i] reaches (>= 1 step, <= N steps per branch) an instance of
    Ts[allowed]; info = (max steps, targets, branches) or the failure reason"""
    allowed = range(len(Ts)) if allowed is None else allowed
    core, tows = Ts[i]
    if C.sym_spine(core)[0] != 'S' or any(not (is_hole(h) and h[0] == 't') for h in tows):
        return False, 'malformed'
    holes = template_holes(Ts[i])
    if any(h[0] == 'x' and 't' + h[1:] in holes for h in holes):
        return False, 'malformed'                       # x<n> and t<n> are the same Lean var n
    work = [(core, dict(tows), next_index(Ts[i]), 0)]
    maxn, targets, branches = 0, set(), 1
    while work:
        t, tab, nxt, n = work.pop()
        h, a = C.sym_spine(t)
        if h in tab:
            branches += 1
            if branches > MAX_BRANCH:
                return False, 'branches'
            for t2, tab2, nxt2 in _split(t, tab, nxt, h):
                if n >= 1:
                    j = _match_any(Ts, allowed, t2, tab2)
                    if j is not None:
                        maxn = max(maxn, n); targets.add(j)
                        continue
                work.append((t2, tab2, nxt2, n))
            continue
        if h != 'S':
            return False, 'var-head'
        if len(a) < 3:
            return False, 'underflow'
        t2 = C.sym_head_step(t)
        n += 1
        j = _match_any(Ts, allowed, t2, tab)
        if j is not None:
            maxn = max(maxn, n); targets.add(j)
            continue
        if n >= N:
            return False, 'fuel'
        work.append((t2, tab, nxt, n))
    return True, (maxn, targets, branches)

_CHECKED = {}

def check_templates(Ts, N):
    """Lean checkTemplates Ts N: every template's closure into Ts within N steps"""
    if not Ts or N < 1:
        return False
    key = repr((Ts, N))
    r = _CHECKED.get(key)
    if r is None:
        r = all(closure(Ts, i, N)[0] for i in range(len(Ts)))
        if len(_CHECKED) > 20000:
            _CHECKED.clear()
        _CHECKED[key] = r
    return r

def _check_all(Ts, allowed, N):
    res = {}
    for i in allowed:
        res[i] = closure(Ts, i, N, allowed)
        if not res[i][0]:
            return None
    return res

def _reachable(res, start):
    seen, stack = {start}, [start]
    while stack:
        for j in res[stack.pop()][1][1]:
            if j not in seen:
                seen.add(j); stack.append(j)
    return seen

def minimise(Ts, N, start=0):
    """(Ts', N'): a closed subset of Ts reachable from Ts[start], greedily minimised (largest templates dropped
    first), start template first, N' the least bound >= the largest step count any branch needs at which Ts' is
    closed (check_templates(Ts', N') holds).  The largest matched step count alone is not enough: the fuel test
    (n >= N -> fail) precedes a head-hole split, so a final match right after a split at step n needs N' = n + 1
    (Stage 438, the (A3) reconnaissance on y 266: Lean and twin alike reject the smaller N)"""
    res = _check_all(Ts, list(range(len(Ts))), N)
    if res is None:
        raise ValueError("minimise: the template set is not closed")
    K = sorted(_reachable(res, start))
    res = _check_all(Ts, K, N)
    for i in sorted(K, key=lambda i: -tsize(Ts[i][0])):
        if i == start or i not in K:
            continue
        K2 = [j for j in K if j != i]
        r2 = _check_all(Ts, K2, N)
        if r2 is not None:
            K, res = sorted(_reachable(r2, start)), r2
            res = _check_all(Ts, K, N)
    order = [start] + [j for j in K if j != start]
    Tm = [Ts[j] for j in order]
    Nm = max(res[j][1][0] for j in K)
    for N2 in range(Nm, N + 1):
        if _check_all(Ts, K, N2) is not None:
            return Tm, N2
    raise ValueError("minimise: the minimised set is not closed within the input bound")

# ---- the extractor (the survey's tower abstraction of a trace) ----
def _trace(st, S, t, END):
    states, lens = [], []
    for n in range(END + 1):
        h, a = st.spine(t)
        if h != S or len(a) < 3:
            return states, lens, 'hnf'
        if n % 100 == 0 and (len(st.node) > STORE_CAP or st.live_size(t, LIVE_CAP) > LIVE_CAP):
            return states, lens, 'large'
        states.append(t); lens.append(len(a))
        t = st_head_step(st, S, t)
    return states, lens, None

def _chain(st, u):
    f, _ = st.node[u]
    k, b = 0, u
    while isinstance(st.node[b], tuple) and st.node[b][0] == f:
        b = st.node[b][1]; k += 1
    return f, k, b

def _tower_heights(st, roots):
    acc = collections.defaultdict(set)
    seen, stack = set(), list(roots)
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        nd = st.node[u]
        if not isinstance(nd, tuple):
            continue
        f, k, b = _chain(st, u)
        if k >= 2:
            acc[(f, b)].add(k); stack.append(f); stack.append(b)
        else:
            stack.append(nd[0]); stack.append(nd[1])
    return acc

def _atom_pat(a):
    return 'S' if a == 'S' else 'x' + a[1:] if a[0] == 'v' and a[1:].isdigit() else a

def _to_pat(st, u, params, memo):
    """pattern: 'S' | shape atom | ('app', f, x) | ('tow', f, b) (a tower f^k b, k >= 2)"""
    r = memo.get(u)
    if r is None:
        nd = st.node[u]
        if not isinstance(nd, tuple):
            r = _atom_pat(nd)
        else:
            f, k, b = _chain(st, u)
            if k >= 2 and (f, b) in params:
                r = ('tow', _to_pat(st, f, params, memo), _to_pat(st, b, params, memo))
            else:
                r = ('app', _to_pat(st, nd[0], params, memo), _to_pat(st, nd[1], params, memo))
        memo[u] = r
    return r

def _to_pat_h(st, u, params, memo):
    """(pattern, heights of its tower occurrences in DFS order: tower, then layer, then base)"""
    r = memo.get(u)
    if r is None:
        nd = st.node[u]
        if not isinstance(nd, tuple):
            r = _atom_pat(nd), ()
        else:
            f, k, b = _chain(st, u)
            if k >= 2 and (f, b) in params:
                pf, hf = _to_pat_h(st, f, params, memo)
                pb, hb = _to_pat_h(st, b, params, memo)
                r = ('tow', pf, pb), (k,) + hf + hb
            else:
                pf, hf = _to_pat_h(st, nd[0], params, memo)
                px, hx = _to_pat_h(st, nd[1], params, memo)
                r = ('app', pf, px), hf + hx
        if len(r[1]) > TEMPLATE_CAP:
            # Stage 440 guard: a duplicating-context trace has exponentially many tower occurrences (tree size); more
            # than TEMPLATE_CAP of them means a tree > TEMPLATE_CAP nodes, which name_towers / share_template refuse
            # anyway, so refusing here changes no candidate set (it only avoids building the exponential tuples)
            raise _TooBig()
        memo[u] = r
    return r

def _concretise(p, hs, mask):
    """the tower occurrences i with mask[i] replaced by their concrete chain of height hs[i]"""
    it = [0]
    def go(p):
        if not isinstance(p, tuple):
            return p
        if p[0] == 'app':
            f = go(p[1]); return ('app', f, go(p[2]))
        i = it[0]; it[0] += 1
        f = go(p[1]); b = go(p[2])
        if mask[i]:
            for _ in range(hs[i]):
                b = ('app', f, b)
            return b
        return ('tow', f, b)
    return go(p)

class _TooBig(Exception):
    pass

def name_towers(p):
    """pattern -> Template: every ('tow', f, b) occurrence a fresh tower hole t<n> (n above the shape indices); the
    layer of a tower is named once, so an inner tower is ONE hole shared by all layers"""
    shapes = [hole_index(a) for a in atoms_of(p, set()) if is_hole(a)]
    nxt, tows, size = [1 + max(shapes, default=-1)], {}, [0]
    def go(u):
        size[0] += 1
        if size[0] > TEMPLATE_CAP:
            raise _TooBig()
        if not isinstance(u, tuple):
            return u
        if u[0] == 'app':
            return ('app', go(u[1]), go(u[2]))
        f, b = go(u[1]), go(u[2])
        h = 't%d' % nxt[0]; nxt[0] += 1
        tows[h] = (f, b)
        return h
    return go(p), tows

MODES = [('d2', lambda v: len(v) >= 2), ('d3m5', lambda v: len(v) >= 3 and max(v) >= 5),
         ('m8', lambda v: len(v) >= 3 and max(v) >= 8)]

# ---- Stage 438: the share mode (offset-linked tower heights as ONE hole plus explicit layers) ----
def share_template(skel, rows):
    """Template from a skeleton (a window pattern with ('tow', f, b) occurrences, heights forgotten) and its height
    rows (the distinct height tuples of the window states with this skeleton, DFS order as _to_pat_h: tower, then
    layer, then base; every height >= 2, as _to_pat_h makes them), so every hole has height >= 2 in every row
    (asserted, unreachable otherwise; see the end of the body).  In the sub-engines Stage 437 could not close, towers
    over the same (layer, base) have heights kappa + c for ONE shared kappa: independent holes lose that link and the
    set is not closed.  So: a position of constant height is concretised (as pos does); the varying
    positions are grouped greedily in DFS order into offset classes (i joins the first representative r with h_i - h_r
    constant over rows); one tower hole per (representative, resolved layer, resolved base), of height h_r + o_min
    (o_i = h_i - h_r, o_min the least offset of the key's positions), position i rendered f^(o_i - o_min) t.  A
    repeated hole binds the same subterm (the strict matcher), so the link needs no new rule in the checker.  Hole
    names t<n> above the shape indices of the whole skeleton (variables inside tower layers and bases included), as
    name_towers; raises _TooBig beyond TEMPLATE_CAP nodes per walk (tree size), as name_towers."""
    rows = sorted(set(rows))
    r0 = rows[0]
    rep, reps = {}, []
    for i in range(len(r0)):
        if len({r[i] for r in rows}) == 1:
            continue
        for r in reps:
            if len({row[i] - row[r] for row in rows}) == 1:
                rep[i] = r
                break
        else:
            reps.append(i); rep[i] = i
    it, size = [0], [0]
    def tick():
        size[0] += 1
        if size[0] > TEMPLATE_CAP:
            raise _TooBig()
    def go(p):
        # the skeleton with constant positions concretised and varying ones as ('pend', key, offset, f, b)
        tick()
        if not isinstance(p, tuple):
            return p
        if p[0] == 'app':
            f = go(p[1]); return ('app', f, go(p[2]))
        i = it[0]; it[0] += 1
        f = go(p[1]); b = go(p[2])
        if i not in rep:
            for _ in range(r0[i]):
                b = ('app', f, b)
            return b
        return ('pend', (rep[i], repr(f), repr(b)), r0[i] - r0[rep[i]], f, b)
    pat = go(skel)
    mins = {}
    def scan(u):
        tick()
        if isinstance(u, tuple):
            if u[0] == 'pend':
                mins[u[1]] = min(mins.get(u[1], u[2]), u[2]); scan(u[3]); scan(u[4])
            else:
                scan(u[1]); scan(u[2])
    size[0] = 0; scan(pat)
    # shape indices from the skeleton: atoms_of walks a ('tow', f, b) node's layer and base, but not the f / b of a
    # ('pend', key, off, f, b) in pat, so a variable occurring only inside a varying tower would be missed there
    shapes = [hole_index(a) for a in atoms_of(skel, set()) if is_hole(a)]
    nxt, names, tows = [1 + max(shapes, default=-1)], {}, {}
    def res(u):
        tick()
        if not isinstance(u, tuple):
            return u
        if u[0] == 'app':
            return ('app', res(u[1]), res(u[2]))
        key, off, f, b = u[1], u[2], res(u[3]), res(u[4])
        if key not in names:
            names[key] = 't%d' % nxt[0]; nxt[0] += 1
            tows[names[key]] = (f, b)
        v = names[key]
        for _ in range(off - mins[key]):
            v = ('app', f, v)
        return v
    size[0] = 0; core = res(pat)
    # unreachable: a hole's height min_rows h_r + o_min is the least height of one of its positions (the one at
    # offset o_min), and every varying position is a tower occurrence of height >= 2 (_to_pat_h makes ('tow', f, b)
    # only for chains with k >= 2)
    assert all(min(r[key[0]] for r in rows) + mins[key] >= 2 for key in names), "share_template: hole height < 2"
    return core, tows

def _share_window(sk, hs):
    """the share candidate of one parametrisation: one template per skeleton (first-appearance order), distinct; None
    when a skeleton's template is too large"""
    groups = {}
    for n in sk:
        groups.setdefault(repr(sk[n]), (sk[n], set()))[1].add(hs[n])
    Ts = []
    try:
        for skel, rows in groups.values():
            Tm = share_template(skel, rows)
            if Tm not in Ts:
                Ts.append(Tm)
    except _TooBig:
        return None
    return Ts

def _window_h(st, cs, LO, HI, params):
    """(hs, sk) over the window: per state n, its tower heights (DFS order) and its skeleton"""
    memo = {}
    th = {n: [_to_pat_h(st, x, params, memo) for x in st.spine(cs[n])[1]] for n in range(LO, HI + 1)}
    hs = {n: sum((h for _, h in th[n]), ()) for n in th}
    if any(len(h) > TEMPLATE_CAP for h in hs.values()):
        raise _TooBig()                                 # the Stage 440 guard of _to_pat_h, over a whole state
    sk = {n: A('S', *[p for p, _ in th[n]]) for n in th}
    tmemo = {}
    if any(_tree_size(p, tmemo) > TEMPLATE_CAP for p in sk.values()):
        raise _TooBig()                                 # Stage 440: a skeleton tree beyond the cap (refused anyway)
    return hs, sk

def _tree_size(t, memo):
    """tree size of a DAG-shared nested tuple (memoised by id; the tuples stay alive in the caller)"""
    stack = [t]
    while stack:
        u = stack[-1]
        if not isinstance(u, tuple) or id(u) in memo:
            stack.pop(); continue
        kids = [v for v in u[1:] if isinstance(v, tuple) and id(v) not in memo]
        if kids:
            stack.extend(kids); continue
        memo[id(u)] = 1 + sum(memo[id(v)] if isinstance(v, tuple) else 1 for v in u[1:])
        stack.pop()
    return memo[id(t)] if isinstance(t, tuple) else 1

def candidate_sets(trace_term, steps=EXTRACT_STEPS):
    """[(mode, templates)]: the window's distinct cores, tower-abstracted, for each parametrisation mode (pos first,
    as the spike ran them), then ('share', Ts) (already named templates) over the pos parametrisation and each MODES
    parametrisation (distinct parameter sets only; none when share_template refuses); None when the trace stops (hnf)
    or grows too large.  The share candidates come last so every term an old mode closes keeps its template set."""
    LO, HI, H = steps // 2, 3 * steps // 4, steps // 4
    st = Store(); S = st.atom('S')
    states, lens, why = _trace(st, S, st.from_sym(trace_term), steps)
    if why:
        return None
    cs = {}
    for n in range(0, HI + 1):
        u = min(lens[n:n + H + 1]) - 3
        h, a = st.spine(states[n])
        cs[n] = st.apps(h, a[:len(a) - u])
    acc = _tower_heights(st, [x for n in range(LO, HI + 1) for x in st.spine(cs[n])[1]])
    out, seen = [], set()
    # pos: parametrise a tower position only when its height varies across the window states of one skeleton
    params = {k for k, v in acc.items() if len(v) >= 2}
    pos_params = frozenset(params)
    try:
        hs, sk = _window_h(st, cs, LO, HI, params)
    except _TooBig:                                     # Stage 440 guard: pos (and its share) would be refused anyway
        hs = sk = None
    pos_hs, pos_sk = hs, sk
    if hs is not None:
        var = collections.defaultdict(lambda: collections.defaultdict(set))
        for n in hs:
            for i, h in enumerate(hs[n]):
                var[repr(sk[n])][i].add(h)
        win = []
        for n in hs:
            v = var[repr(sk[n])]
            p = _concretise(sk[n], hs[n], [len(v[i]) == 1 for i in range(len(hs[n]))])
            if p not in win:
                win.append(p)
        out.append(('pos', win))
    for mode, pred in MODES:
        params = frozenset(k for k, v in acc.items() if pred(v))
        if params in seen:
            continue
        seen.add(params)
        memo = {}
        win = []
        for n in range(LO, HI + 1):
            p = A('S', *[_to_pat(st, x, params, memo) for x in st.spine(cs[n])[1]])
            if p not in win:
                win.append(p)
        out.append((mode, win))
    shared = set()
    for params in [pos_params] + [frozenset(k for k, v in acc.items() if pred(v)) for _, pred in MODES]:
        if params in shared:
            continue
        shared.add(params)
        try:
            hs, sk = (pos_hs, pos_sk) if params == pos_params else _window_h(st, cs, LO, HI, params)
        except _TooBig:
            continue
        if hs is None:
            continue
        win = _share_window(sk, hs)
        if win is not None:
            out.append(('share', win))
    return out

def extract_templates_mode(trace_term, steps=EXTRACT_STEPS):
    """(mode, Ts): the first candidate set (modes pos, d2, d3m5, m8, then share) whose templates check_templates
    accepts at N = TMPL_N, or None"""
    cands = candidate_sets(trace_term, steps)
    if cands is None:
        return None
    for mode, win in cands:
        if len(win) > MAX_TEMPLATES:
            continue
        try:
            Ts = win if mode == 'share' else [name_towers(p) for p in win]
        except _TooBig:
            continue
        if check_templates(Ts, TMPL_N):
            return mode, Ts
    return None

def extract_templates(trace_term, steps=EXTRACT_STEPS):
    """the templates of extract_templates_mode, or None"""
    r = extract_templates_mode(trace_term, steps)
    return None if r is None else r[1]

# ---- the tower-regularity filter (the survey's family_key: the tower-abstracted phase set settles) ----
def tower_regular(t, ysym=None, N=REG_STEPS):
    st = Store(); S = st.atom('S')
    yid = st.from_sym(ysym) if ysym is not None else None
    u = st.from_sym(t)
    tab, memo = {}, {}
    def mk(k):
        i = tab.get(k)
        if i is None:
            i = tab[k] = len(tab)
        return i
    def ab(t0):
        stack = [t0]
        while stack:
            v = stack[-1]
            if v in memo:
                stack.pop(); continue
            nd = st.node[v]
            if v == yid:
                memo[v] = mk(('Y',)); stack.pop(); continue
            if not isinstance(nd, tuple):
                memo[v] = mk(('S',) if nd == 'S' else ('V',)); stack.pop(); continue
            f, k, b = _chain(st, v)
            kids = (f, b) if k >= 2 else nd
            need = [w for w in kids if w not in memo]
            if need:
                stack.extend(need); continue
            memo[v] = mk(('T' if k >= 2 else 'A', memo[kids[0]], memo[kids[1]])); stack.pop()
        return memo[t0]
    q1, q2 = set(), set()
    for n in range(N + 1):
        h, a = st.spine(u)
        if h != S or len(a) < 3:
            return False
        if n % 100 == 0 and (len(st.node) > STORE_CAP or st.live_size(u, LIVE_CAP) > LIVE_CAP):
            return False
        if n >= N // 2:
            sig = tuple(ab(x) for x in a[:3])
            (q1 if n < 3 * N // 4 else q2).add(sig)
            if len(q1) > 60:
                return False
        u = st_head_step(st, S, u)
    return q2 <= q1

# ---- witnesses (eKind's data) ----
def e_kind(t, w):
    """twin of Lean eKind t w: ('ediv', eng, items, w) when t head-reduces in n0 steps to a spine h a_1 .. a_M with
    M >= m, m = the arity of Ts[i]'s core, and h a_1 .. a_m an instance of Ts[i]; else None.  Stage 440: a witness
    with w['kind'] == 'ctx' is a context-tower witness (Lean EWitness.ctx), checked by stage440_ctx.e_kind_c"""
    if w.get('kind') == 'ctx':
        import stage440_ctx as X
        return X.e_kind_c(t, w)
    Ts, N, n0, i, m = w['Ts'], w['N'], w['n0'], w['i'], w['m']
    if not (0 <= i < len(Ts)) or len(C.sym_spine(Ts[i][0])[1]) != m or not check_templates(Ts, N):
        return None
    u = t
    for _ in range(n0):
        u = C.sym_head_step(u)
        if u is None:
            return None
    h, a = C.sym_spine(u)
    if len(a) < m:
        return None
    eng = A(h, *a[:m])
    if match_template(Ts[i], (eng, {})) is None:
        return None
    return ('ediv', eng, a[m:], w)

def _entry(Ts, t, limit=ENTRY_LIMIT):
    u = t
    for n in range(limit + 1):
        h, a = C.sym_spine(u)
        if h != 'S':
            return None
        for j, T in enumerate(Ts):
            m = len(C.sym_spine(T[0])[1])
            if len(a) >= m and match_template(T, (A(h, *a[:m]), {})) is not None:
                return n, j
        u = C.sym_head_step(u)
        if u is None:
            return None
    return None

STATS = collections.Counter()
CTX_FALLBACK = [True]   # Stage 440: raw_witness's context-tower fallback (certify_templates' first pass turns it off)
WITNESSES = [True]      # Stage 441: False = no template witnesses at all (raw_witness -> None; CLI census-e)

def raw_witness(t, ysym=None):
    """{Ts, N, n0, i, m} with Ts the whole closed candidate set and N = TMPL_N (re-checked by e_kind), or None; the
    search uses these (the items depend only on n0 and Ts[i]) and minimises only the witnesses a certificate uses.
    Stage 441: None whenever WITNESSES[0] is False (census-e: no template witness ever, so no ediv rule arises)"""
    if not WITNESSES[0]:
        STATS['no-witness-mode'] += 1
        return None
    if not tower_regular(t, ysym):
        STATS['not-tower-regular'] += 1
        if not CTX_FALLBACK[0]:
            return None
        # Stage 440: the oracle fallback -- a context-tower witness (stage440_ctx), only on a not-tower-regular side
        import stage440_ctx as X
        w = X.raw_witness_c(t)
        if w is not None:
            STATS['ctx-witness'] += 1
        return w
    r = extract_templates_mode(t)
    if r is None:
        STATS['extract-fail'] += 1
        return None
    mode, Ts = r
    e = _entry(Ts, t)
    if e is None:
        STATS['no-entry'] += 1
        return None
    n0, j = e
    # 'mode': the accepted extractor mode (bookkeeping only; not part of Lean's TemplateWitness)
    w = {'Ts': Ts, 'N': TMPL_N, 'n0': n0, 'i': j, 'm': len(C.sym_spine(Ts[j][0])[1]), 'mode': mode}
    if e_kind(t, w) is None:
        raise AssertionError(f"witness re-check failed: {t}")
    STATS['witness'] += 1
    if mode == 'share':
        STATS['share-witness'] += 1
    return w

def minimise_witness(w):
    """the same entry (n0, the template Ts[i], m) over the minimised set (start template first, i = 0); a ctx witness
    (Stage 440) through stage440_ctx.minimise_witness_c"""
    if w.get('kind') == 'ctx':
        import stage440_ctx as X
        return X.minimise_witness_c(w)
    Tm, N = minimise(w['Ts'], w['N'], w['i'])
    return {'Ts': Tm, 'N': N, 'n0': w['n0'], 'i': 0, 'm': w['m'], 'mode': w.get('mode')}

def witness(t, ysym=None):
    """{Ts, N, n0, i, m} (minimised, re-checked by e_kind) for a tower-regular head-divergent t, else None"""
    w = raw_witness(t, ysym)
    if w is None:
        return None
    wm = minimise_witness(w)
    if e_kind(t, wm) is None:
        raise AssertionError(f"minimised witness re-check failed: {t}")
    return wm

_WIT = {}

def reset_caches():
    _WIT.clear(); _CHECKED.clear(); STATS.clear()
    if 'stage440_ctx' in sys.modules:                  # Stage 440: the context checker's memo
        sys.modules['stage440_ctx'].reset_caches()

def ekind(t, ysym):
    """the search's oracle: e_kind(t, witness(t)) (cached per y), None without a witness"""
    k = _WIT.get(t, 0)
    if k == 0:
        w = raw_witness(t, ysym)
        k = _WIT[t] = e_kind(t, w) if w is not None else None
    return k

# ---- the certificate twin (COPY of Stage 436's check_cert, extended) ----
def _div_items(t, w):
    """the items of a divergent side: .div h as (sKind, w = None) or .ediv eng as w (eKind)"""
    if w is None:
        k = C.skind(t)
        return k[2] if k is not None and k[0] == 'div' else None
    e = e_kind(t, w)
    return e[2] if e is not None else None

def epeel_pair(x, xp, i, wl, wr):
    """The item pair an epeel at index i compares (x's items under wl, xp's under wr), or None. Shared with
    stage441_unfold.check_cert_e."""
    ix, iy = _div_items(x, wl), _div_items(xp, wr)
    if ix is None or iy is None:
        return None
    ax, ay = C.aligned(ix, iy)
    return (ax[i], ay[i]) if i < len(ax) else None

def check_cert(D, q, ysym, lsym, fuel, x, xp, cert):
    """Python twin of Lean checkCert D q with the template rules: does cert refute the joinability of x and xp?"""
    tag = cert[0]
    if tag in ('unfoldEL', 'unfoldER'):                 # Stage 441: Lean checkCert maps these to false (checkCertE
        return False                                    # only, stage441_unfold.check_cert_e)
    if tag in ('unfoldL', 'unfoldR'):                   # per-rule guard: only the W-atom side's sKind
        if fuel == 0:
            return False
        _, cs = cert
        k, other = (C.skind(x), xp) if tag == 'unfoldL' else (C.skind(xp), x)
        if k is None or k[0] != 'div':
            return False
        wa = C.w_alts(ysym, lsym, k[1])
        if wa is None:
            return False
        e, alts = wa
        if len(cs) != len(alts):
            return False
        for alt, c in zip(alts, cs):
            t = C.unfolded(e, alt, k[2])
            if not (check_cert(D, q, ysym, lsym, fuel - 1, t, other, c) if tag == 'unfoldL'
                    else check_cert(D, q, ysym, lsym, fuel - 1, other, t, c)):
                return False
        return True
    if tag == 'ehnfVsDiv':
        _, w = cert
        kx, ky = C.skind(x), C.skind(xp)
        return ((kx is not None and kx[0] == 'hnf' and e_kind(xp, w) is not None)
                or (ky is not None and ky[0] == 'hnf' and e_kind(x, w) is not None))
    if tag == 'epeel':
        if fuel == 0:
            return False
        _, i, c, wl, wr = cert
        pr = epeel_pair(x, xp, i, wl, wr)
        return pr is not None and check_cert(D, q, ysym, lsym, fuel - 1, pr[0], pr[1], c)
    kx, ky = C.skind(x), C.skind(xp)
    if kx is None or ky is None:
        return False
    if tag == 'arity':
        return kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] != ky[1]
    if tag == 'hnfVsDiv':
        return {kx[0], ky[0]} == {'hnf', 'div'}
    if tag == 'engShift':
        return S6.eng_shift_ok(D, q, kx, ky)
    if tag == 'hnfArg':
        _, i, c = cert
        return (kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] == ky[1] and i < kx[1]
                and check_cert(D, q, ysym, lsym, fuel, kx[2][i], ky[2][i], c))
    if fuel == 0:
        return False
    if tag == 'peel':
        _, i, c = cert
        if kx[0] != 'div' or ky[0] != 'div':
            return False
        ax, ay = C.aligned(kx[2], ky[2])
        return i < len(ax) and check_cert(D, q, ysym, lsym, fuel - 1, ax[i], ay[i], c)
    return False

# ---- the search (COPY of Stage 436's _search plus the spike's ediv branch) ----
def _unfolds(D, q, ysym, lsym, x, xp, kx, ky, depth):
    for tag, k, other in (('unfoldL', kx, xp), ('unfoldR', ky, x)):
        if k is None or k[0] != 'div':
            continue
        wa = C.w_alts(ysym, lsym, k[1])
        if wa is None:
            continue
        e, alts = wa
        cs = []
        for alt in alts:
            t = C.unfolded(e, alt, k[2])
            c = (search(D, q, ysym, lsym, t, other, depth - 1) if tag == 'unfoldL'
                 else search(D, q, ysym, lsym, other, t, depth - 1))
            if not c:
                cs = None
                break
            cs.append(c)
        if cs:
            return (tag, cs)
    return None

def search(D, q, ysym, lsym, x, xp, depth):
    """depth-bounded search: a certificate (with template witnesses for divergent sides) or None"""
    kx, ky = C.skind(x), C.skind(xp)
    if kx is None or ky is None:
        ex = kx if kx is not None else ekind(x, ysym)
        ey = ky if ky is not None else ekind(xp, ysym)
        if ex is None or ey is None:
            return None
        if ex[0] == 'hnf' or ey[0] == 'hnf':
            return ('ehnfVsDiv', ex[3] if ex[0] == 'ediv' else ey[3])
        if depth == 0:
            return None
        ax, ay = C.aligned(ex[2], ey[2])
        for i, (a, b) in enumerate(zip(ax, ay)):
            c = search(D, q, ysym, lsym, a, b, depth - 1)
            if c:
                return ('epeel', i, c, ex[3] if ex[0] == 'ediv' else None, ey[3] if ey[0] == 'ediv' else None)
        return _unfolds(D, q, ysym, lsym, x, xp, kx, ky, depth)
    if kx[0] == 'hnf' and ky[0] == 'hnf':
        if kx[1] != ky[1]:
            return ('arity',)
        for i, (a, b) in enumerate(zip(kx[2], ky[2])):
            c = search(D, q, ysym, lsym, a, b, depth)
            if c:
                return ('hnfArg', i, c)
        return None
    if kx[0] == 'hnf' or ky[0] == 'hnf':
        return ('hnfVsDiv',)
    if S6.eng_shift_ok(D, q, kx, ky):
        return ('engShift',)
    if depth == 0:
        return None
    ax, ay = C.aligned(kx[2], ky[2])
    for i, (a, b) in enumerate(zip(ax, ay)):
        c = search(D, q, ysym, lsym, a, b, depth - 1)
        if c:
            return ('peel', i, c)
    return _unfolds(D, q, ysym, lsym, x, xp, kx, ky, depth)

def find_cert(D, q, ysym, lsym, x, xp, maxdepth=CERT_FUEL):
    for depth in range(maxdepth + 1):
        c = search(D, q, ysym, lsym, x, xp, depth)
        if c:
            if not check_cert(D, q, ysym, lsym, maxdepth, x, xp, c):
                raise AssertionError(f"search produced a certificate the checker rejects: {c}")
            return c
    return None

def witnesses_of(c, acc=None):
    """the distinct witnesses a certificate carries (first-occurrence order)"""
    acc = [] if acc is None else acc
    tag = c[0]
    ws = []
    if tag == 'ehnfVsDiv':
        ws = [c[1]]
    elif tag == 'epeel':
        ws = [w for w in (c[3], c[4]) if w is not None]
    for w in ws:
        if all(w is not v and w != v for v in acc):
            acc.append(w)
    if tag in ('hnfArg', 'peel', 'epeel'):
        witnesses_of(c[2], acc)
    elif tag in ('unfoldEL', 'unfoldER'):              # Stage 441
        witnesses_of(c[1], acc)
    elif tag in ('unfoldL', 'unfoldR'):
        for k in c[1]:
            witnesses_of(k, acc)
    return acc

def minimise_cert(c, mp):
    """c with every (raw) witness replaced by its minimised version (mp: id -> minimised, shared per y)"""
    def mw(w):
        if w is None:
            return None
        if id(w) not in mp:
            mp[id(w)] = (w, minimise_witness(w))       # keep w alive so its id is not reused
        return mp[id(w)][1]
    tag = c[0]
    if tag == 'ehnfVsDiv':
        return ('ehnfVsDiv', mw(c[1]))
    if tag == 'epeel':
        return ('epeel', c[1], minimise_cert(c[2], mp), mw(c[3]), mw(c[4]))
    if tag in ('hnfArg', 'peel'):
        return (tag, c[1], minimise_cert(c[2], mp))
    if tag in ('unfoldEL', 'unfoldER'):                 # Stage 441
        return (tag, minimise_cert(c[1], mp))
    if tag in ('unfoldL', 'unfoldR'):
        return (tag, [minimise_cert(k, mp) for k in c[1]])
    return c

# ---- routes ----
def check_layers3(ysym, lsym, q, certs, D=None):
    D = [] if D is None else D
    for d, s, c in certs:
        if not (1 <= d <= q - 1 and s + d < q
                and check_cert(D, q, ysym, lsym, CERT_FUEL, C.left_slot(lsym, s), C.right_slot(lsym, s + d), c)):
            return False, D
        D = S6.close_d(q, D, d)
    return True, D

def check_route(ystr, r):
    """re-check a certify3 result with the twin (every route)"""
    ry, lsym = C.sym_round(ystr)
    q, ysym = len(lsym), C.sym_parse(ystr)
    via = r['via'] if r['route'] == 'templates' else r['route']
    if via == 'shift':
        s, c = r['cert']
        return q >= 3 and s in (0, 1) and check_cert([], q, ysym, lsym, CERT_FUEL, C.left_slot(lsym, s),
                                                     C.right_slot(lsym, s + q - 2), c)
    if via == 'direct':
        return q >= 2 and check_cert([], q, ysym, lsym, CERT_FUEL, W.wbase_left(ysym), 'v3', r['cert'])
    if via == 'closed':
        return q >= 2 and check_cert([], q, ysym, lsym, CERT_FUEL, W.wbase_left(ysym), W.wbase_right1(ysym),
                                     r['cert'])
    if via == 'closedE':                                # Stage 441: Lean Layer2Slots.ofCertE
        import stage441_unfold as U
        return q >= 2 and U.check_cert_e([], q, ysym, lsym, U.TAB0, U.FUEL_E, W.wbase_left(ysym),
                                         W.wbase_right1(ysym), r['cert'])
    ok, D = check_layers3(ysym, lsym, q, r['layers'])
    if via == 'layers':
        return ok and q >= 3 and (q - 2) in D
    if via == 'wlayers':
        return ok and q >= 2 and check_cert(D, q, ysym, lsym, CERT_FUEL, W.wbase_left(ysym), 'v3', r['cert'])
    return False

def certify_templates(ystr):
    """Stage 436's route chain (shift, direct, layers, wlayers) with the template-witnessed search; Stage 439: the
    closed W-base pair (wbase_left, wbase_right1) after direct, before the layered loop.  Stage 440: the chain runs
    first WITHOUT the context-tower fallback and, only when no route certifies, again with it -- so every y an
    earlier stage certified keeps its route and certificate (STATS are the last pass's).  Stage 441: closedE (the
    closed pair under check_cert_e, engine unfolding) runs ONCE, only after BOTH passes certified nothing (fix round
    2: no earlier certificate moves, also not one of the ctx pass); with WITNESSES off (census-e) the second pass is
    skipped (it would repeat the first) and closedE follows the single pass"""
    try:
        CTX_FALLBACK[0] = False
        out = _certify_templates(ystr)
    finally:
        CTX_FALLBACK[0] = True
    if out['via'] is None and WITNESSES[0]:
        out = _certify_templates(ystr)
    if out['via'] is None and out['q'] >= 2:
        # Stage 441: the closed pair with engine unfolding, LAST (every earlier route keeps its y); the layers found
        # by the chain are not part of this route (ofCertE uses none), so they are dropped
        import stage441_unfold as U
        ysym, lsym = C.sym_parse(ystr), out['lsym']
        c = U.find_cert_e([], out['q'], ysym, lsym, U.TAB0, W.wbase_left(ysym), W.wbase_right1(ysym))
        if c:
            out.update(via='closedE', cert=c, layers=[], D=[])
    return out

def _certify_templates(ystr):
    _WIT.clear(); STATS.clear()
    ry, lsym = C.sym_round(ystr)
    q, ysym = len(lsym), C.sym_parse(ystr)
    out = {'q': q, 'ry': ry, 'lsym': lsym, 'via': None, 'cert': None, 'layers': [], 'D': []}
    if q >= 3:
        for s in (0, 1):
            c = find_cert([], q, ysym, lsym, C.left_slot(lsym, s), C.right_slot(lsym, s + q - 2))
            if c:
                out.update(via='shift', cert=(s, c))
                return out
    if q >= 2:
        c = find_cert([], q, ysym, lsym, W.wbase_left(ysym), 'v3')
        if c:
            out.update(via='direct', cert=c)
            return out
        c = find_cert([], q, ysym, lsym, W.wbase_left(ysym), W.wbase_right1(ysym))
        if c:
            out.update(via='closed', cert=c)
            return out
    D, layers = [], []
    changed = q >= 2
    while changed and (q - 2) not in D:
        changed = False
        for d in range(1, q):
            if d in D:
                continue
            for s in range(q - d):
                c = find_cert(D, q, ysym, lsym, C.left_slot(lsym, s), C.right_slot(lsym, s + d))
                if c:
                    layers.append((d, s, c))
                    D = S6.close_d(q, D, d)
                    changed = True
                    break
            if (q - 2) in D:
                break
    out.update(layers=layers, D=D)
    if q >= 3 and (q - 2) in D:
        out.update(via='layers')
    elif q >= 2 and D:
        c = find_cert(D, q, ysym, lsym, W.wbase_left(ysym), 'v3')
        if c:
            out.update(via='wlayers', cert=c)
    return out

def certify3(ystr):
    """certify2 (routes shift / direct / layers / wlayers), then the template-witnessed chain (route 'templates');
    ok, route, via, cert, layers, witnesses (distinct, first-occurrence order)"""
    r = S6.certify2(ystr)
    if r['ok']:
        out = dict(r)
        out.update(via=None, witnesses=[])
        return out
    rt = certify_templates(ystr)
    out = dict(r)
    out.update(rt, route='templates' if rt['via'] else None, ok=rt['via'] is not None, witnesses=[])
    if out['ok']:
        mp = {}
        mc = lambda c: minimise_cert(c, mp)
        out['layers'] = [(d, s, mc(c)) for d, s, c in rt['layers']]
        if rt['via'] == 'shift':
            out['cert'] = (rt['cert'][0], mc(rt['cert'][1]))
        elif rt['cert'] is not None:
            out['cert'] = mc(rt['cert'])
        certs = [c for _, _, c in out['layers']] + ([out['cert'][1]] if rt['via'] == 'shift' else
                                                     [out['cert']] if out['cert'] is not None else [])
        ws = []
        for c in certs:
            witnesses_of(c, ws)
        out['witnesses'] = ws
        if not check_route(ystr, out):
            raise AssertionError(f"template route rejected by the twin: {ystr}")
    return out

def classify3(ystr):
    """Stage 436's classes, with ok:templates tried when certify2 leaves y uncertified"""
    k = S6.classify2(ystr)
    if k == 'uncertified' and certify_templates(ystr)['via'] is not None:
        return 'ok:templates'
    return k

def census(N, report=None):
    t = collections.Counter()
    for n in range(1, N + 1):
        for y in W.terms(n):
            t[(n, classify3(y))] += 1
        if report:
            report(n, t)
    return t

# ---- concrete validation (the spike's sanity check: random instances reach a template within N steps) ----
def instance(T, rnd, heights=(2, 2, 3, 4, 5, 9)):
    """a random coherent instance of T's core: fresh atoms for the shape holes, one random height per tower hole"""
    core, tows = T
    val = {}
    def sub(t):
        if isinstance(t, tuple):
            return ('app', sub(t[1]), sub(t[2]))
        if t in tows:
            if t not in val:
                f, b = tows[t]
                fv, v = sub(f), sub(b)
                for _ in range(rnd.choice(heights)):
                    v = ('app', fv, v)
                val[t] = v
            return val[t]
        return 'a' + t[1:] if is_hole(t) else t
    return sub(core)

def validate_concrete(Ts, N, trials, rnd):
    """failures: random instances (2 trailing atoms) of each template that do not reach an instance of Ts in 1..N
    concrete head steps"""
    fails = 0
    for T in Ts:
        for _ in range(trials):
            u = A(instance(T, rnd), 'b0', 'b1')
            good = False
            for _n in range(N):
                u = C.sym_head_step(u)
                if u is None:
                    break
                if any(match_template(T2, (u, {})) is not None for T2 in Ts):
                    good = True
                    break
            fails += not good
    return fails

def offset_mutants(Ts):
    """the template sets with one tower occurrence of one template wrapped in one more layer (offset + 1)"""
    out = []
    for i, (core, tows) in enumerate(Ts):
        for h, (f, b) in tows.items():
            out.append(Ts[:i] + [(subst_atom(core, h, A(f, h)), tows)] + Ts[i + 1:])
    return out

# ---- Lean emission (the shapes Task 3 fixes; pinned in the tests) ----
def lean_template(T):
    core, tows = T
    return (f"⟨{C.lean_sterm(core)}, [" + ", ".join(
        f"({hole_index(h)}, {C.lean_sterm(f)}, {C.lean_sterm(b)})" for h, (f, b) in tows.items()) + "]⟩")

EWITNESS = False    # Stage 440: render witnesses as Lean EWitness literals (emit-examples --ewitness)

def lean_witness(w):
    """the Lean TemplateWitness literal ⟨Ts, N, n₀, i, m⟩; with EWITNESS (Stage 440) the EWitness literal
    (.plain ⟨…⟩) / (.ctx ⟨…⟩) (a ctx witness has no TemplateWitness form: ValueError without the flag)"""
    if w.get('kind') == 'ctx':
        if not EWITNESS:
            raise ValueError("lean_witness: a ctx witness renders only as an EWitness (--ewitness)")
        import stage440_ctx as X
        return f"(.ctx {X.lean_witness_c(w)})"
    lit = f"⟨{C.lean_list(w['Ts'], lean_template)}, {w['N']}, {w['n0']}, {w['i']}, {w['m']}⟩"
    return f"(.plain {lit})" if EWITNESS else lit

def lean_cert(c, wname=lean_witness):
    """the Lean Cert literal; wname renders a witness (default: its literal; the emitter passes def names)"""
    tag = c[0]
    if tag in ('arity', 'hnfVsDiv', 'engShift'):
        return '.' + tag
    if tag in ('hnfArg', 'peel'):
        return f"(.{tag} {c[1]} {lean_cert(c[2], wname)})"
    if tag in ('unfoldEL', 'unfoldER'):                 # Stage 441
        return f"(.{tag} {lean_cert(c[1], wname)})"
    if tag == 'ehnfVsDiv':
        return f"(.ehnfVsDiv {wname(c[1])})"
    if tag == 'epeel':
        opt = lambda w: 'none' if w is None else f"(some {wname(w)})"
        return f"(.epeel {c[1]} {lean_cert(c[2], wname)} {opt(c[3])} {opt(c[4])})"
    return f"(.{tag} [{', '.join(lean_cert(k, wname) for k in c[1])}])"

def example_name(i, prefix='yT'):
    return f"{prefix}{i:02d}"

def example_decls(i, ystr, r, prefix='yT'):
    """the Lean declarations of one template-route y: Layer2Round by Layer2Round.ofSym, the witnesses as named
    TemplateWitness defs, the certificate(s) of the route r['via'], Layer2Slots through the matching constructor"""
    n, via, ws = example_name(i, prefix), r['via'], r['witnesses']
    def wname(w):
        for k, v in enumerate(ws):
            if v is w or v == w:
                return f"{n}w{k}"
        raise ValueError("certificate witness missing from r['witnesses']")
    lines = [
        f"/-- `{ystr}`: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']}; route {via}, "
        f"{len(ws)} template {'witness' if len(ws) == 1 else 'witnesses'} -/",
        f"def {n} : Term := {lean_literal(parse(ystr))}",
        f"def {n}sym : STerm := {C.lean_sterm(C.sym_parse(ystr))}",
        f"def {n}l : List STerm := {C.lean_list(r['lsym'], C.lean_sterm)}",
        f"def {n}g : List STerm := {C.lean_list(r['gsym'], C.lean_sterm)}",
        f"def {n}R : Layer2Round {n} (lOf {n}l) {r['q']} := Layer2Round.ofSym {n} {n}sym {n}l {n}g "
        f"{r['ry']} {r['rH']} {r['q']} {r['sW']} {r['sH']} (by decide) rfl (by decide) (by decide) (by decide) rfl "
        f"(by decide) (by decide) rfl (by decide) (by decide)"]
    for k, w in enumerate(ws):
        lines.append(f"/-- |Ts| = {len(w['Ts'])}, N = {w['N']}, n₀ = {w['n0']}, i = {w['i']}, m = {w['m']} -/")
        lines.append(f"def {n}w{k} : {'EWitness' if EWITNESS else 'TemplateWitness'} := {lean_witness(w)}")
    if via in ('layers', 'wlayers'):
        lines.append(f"def {n}certs : List (Nat × Nat × Cert) := "
                     + C.lean_list(r['layers'], lambda l: f"({l[0]}, {l[1]}, {lean_cert(l[2], wname)})"))
    if via == 'shift':
        s, c = r['cert']
        lines.append(f"def {n}cert : Nat × Cert := ({s}, {lean_cert(c, wname)})")
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofShiftCert {n}R {n}sym (by decide) rfl (by decide) (by decide) "
                     f"{n}cert.1 {n}cert.2 (by decide)")
    elif via == 'direct':
        lines.append(f"def {n}cert : Cert := {lean_cert(r['cert'], wname)}")
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofWCert {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)")
    elif via == 'closed':
        lines.append(f"def {n}cert : Cert := {lean_cert(r['cert'], wname)}")
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofWCertClosed {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)")
    elif via == 'closedE':                              # Stage 441
        lines.append(f"def {n}cert : Cert := {lean_cert(r['cert'], wname)}")
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofCertE {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)")
    elif via == 'layers':
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofLayers {n}R {n}sym (by decide) rfl (by decide) (by decide) {n}certs (by decide)")
    elif via == 'wlayers':
        lines.append(f"def {n}cert : Cert := {lean_cert(r['cert'], wname)}")
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofWLayers {n}R {n}sym (by decide) rfl (by decide) {n}certs {n}cert (by decide)")
    else:
        raise ValueError(f"{ystr}: no template route")
    lines.append("")
    return "\n".join(lines)

def emit_examples(path, ys=None, prefix='yT'):
    """write the Lean file of the template-route y (default Y_TEMPLATES): each certify3 result (route 'templates',
    re-checked by the twin) as Layer2Round + witnesses + certificate + Layer2Slots, all by decide; declarations are
    named prefix00, prefix01, .. (Stage 437 yT, Stage 438 yS)"""
    ys = Y_TEMPLATES if not ys else ys
    parts = ["-- Generated by probes/stage437_templates.py emit-examples: trailing arguments y certified only with",
             "-- template witnesses (Stage 437): certify2 fails, certify3 succeeds through the route the search used",
             "-- (Layer2Slots.ofShiftCert / ofWCert / ofLayers / ofWLayers) with certificates containing ehnfVsDiv / epeel",
             "-- rules; every witness's template set is re-checked by checkTemplates inside eKind, by decide.",
             "import CombinatorCalculusPlayground.Universality.Certificates", "", "open Term", "",
             "set_option maxRecDepth 8000", ""]
    for i, ystr in enumerate(ys):
        reset_caches()
        r = certify3(ystr)
        if r['route'] != 'templates':
            raise ValueError(f"{ystr}: route {r['route']}, not templates")
        parts.append(example_decls(i, ystr, r, prefix))
    with open(path, 'w') as f:
        f.write("\n".join(parts))

# ---- the 567 y uncovered by Stage 436 ----
def leaves(ystr):
    return ystr.replace('(', ' ').replace(')', ' ').split().count('S')

def uncovered(N=12):
    """[(n, y)] with Stage 436's class 'uncertified', terms(n) order, n <= N (slow: the full certify2 census)"""
    return [(n, y) for n in range(1, N + 1) for y in W.terms(n) if S6.classify2(y) == 'uncertified']

def read_list(path):
    out = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        parts = line.split(None, 3)
        y = parts[3] if len(parts) == 4 and parts[0] in ('A', 'B') else line
        out.append((leaves(y), y))
    return out

class Timeout(Exception):
    pass

def _alarm(sig, frm):
    raise Timeout()

def _cert_children(c):
    """the sub-certificates of c: [] for a known leaf rule, ValueError on an unknown tag"""
    if c[0] in ('peel', 'hnfArg', 'epeel'):
        return [c[2]]
    if c[0] in ('unfoldEL', 'unfoldER'):                # Stage 441
        return [c[1]]
    if c[0] in ('unfoldL', 'unfoldR'):
        return list(c[1])
    if c[0] in ('arity', 'hnfVsDiv', 'ehnfVsDiv', 'engShift'):
        return []
    raise ValueError(f"unknown certificate tag {c[0]!r}")

def cert_depth(c):
    """the nesting depth of a certificate (leaf rules 0)"""
    return 1 + max(map(cert_depth, ch)) if (ch := _cert_children(c)) else 0

def cert_tags(c, acc=None):
    """the sorted distinct rule tags of a certificate"""
    acc = set() if acc is None else acc
    acc.add(c[0])
    for k in _cert_children(c):
        cert_tags(k, acc)
    return sorted(acc)

def cert_count(c, tags):
    """the number of nodes of c with a tag in tags"""
    return (c[0] in tags) + sum(cert_count(k, tags) for k in _cert_children(c))

def cert_branch_max(c, tags):
    """the largest number of nodes with a tag in tags on one root-to-leaf branch of c"""
    return (c[0] in tags) + max((cert_branch_max(k, tags) for k in _cert_children(c)), default=0)

def wit_summary(w):
    d = {'nT': len(w['Ts']), 'N': w['N'], 'n0': w['n0'], 'm': w['m'], 'mode': w.get('mode'),
         'size': sum(tsize(T[0]) + sum(tsize(f) + tsize(b) for f, b in T[1].values()) for T in w['Ts'])}
    if w.get('kind') == 'ctx':                          # Stage 440 (plain rows unchanged)
        d['kind'] = 'ctx'
    return d

def rerun567(start, listpath=None, out=None):
    """one chunk (<= CHUNK y from list index start) of the list, appended to out (default RERUN); 'i' is the list
    index, and indices already in out are skipped; for a list other than Stage 437's, a row whose y is in the committed
    RERUN also carries 'i437', its index there (RERUN is only read)"""
    out = out or RERUN
    ys = uncovered(12) if listpath == 'recompute' else read_list(listpath or LIST567)
    i437 = {}
    if listpath is not None and os.path.abspath(listpath) != os.path.abspath(LIST567) \
            and os.path.abspath(out) != os.path.abspath(RERUN) and os.path.exists(RERUN):
        for line in open(RERUN):
            r = json.loads(line)
            i437[r['y']] = r['i']
    done = set()
    if os.path.exists(out):
        for line in open(out):
            done.add(json.loads(line)['i'])
    signal.signal(signal.SIGALRM, _alarm)
    with open(out, 'a') as f:
        for i in range(start, min(start + CHUNK, len(ys))):
            if i in done:
                continue
            n, y = ys[i]
            reset_caches()
            rec = {'i': i, 'y': y, 'n': n}
            if y in i437:
                rec['i437'] = i437[y]
            t0 = time.time()
            signal.alarm(Y_TIMEOUT)
            try:
                r = certify3(y)
                signal.alarm(0)
                rec.update(q=r['q'], status='ok' if r['ok'] else 'fail', route=r['route'], via=r.get('via'),
                           witnesses=[wit_summary(w) for w in r['witnesses']])
                if r['ok'] and r.get('via') in ('direct', 'closed', 'closedE', 'wlayers'):
                    rec.update(cdepth=cert_depth(r['cert']), tags=cert_tags(r['cert']))
                if r['ok'] and r.get('via') == 'closedE':     # Stage 441: engine unfolds (total, max per branch)
                    rec.update(eunf=cert_count(r['cert'], ('unfoldEL', 'unfoldER')),
                               eunf_branch=cert_branch_max(r['cert'], ('unfoldEL', 'unfoldER')))
            except Timeout:
                rec.update(status='timeout')
            except Exception as e:
                signal.alarm(0)
                rec.update(status='error', err=repr(e)[:200])
            signal.alarm(0)
            rec.update(stats=dict(STATS), sec=round(time.time() - t0, 2),
                       rss=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20))
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(i, rec['status'], rec.get('route'), rec.get('via'), len(rec.get('witnesses', [])), rec['sec'],
                  rec['rss'], flush=True)

# ---- summary ----
def dist(xs):
    xs = sorted(xs)
    if not xs:
        return "-"
    return f"min {xs[0]}, median {xs[len(xs) // 2]}, max {xs[-1]} (n = {len(xs)})"

def summarise_rerun(path=RERUN, title="the 567 y uncovered by Stage 436", base=32534, base_label="Stage 436",
                    source="Stage 436's class 'uncertified' through 12 leaves"):
    """the re-run summary; base = the census count before the re-run (its y-set is not re-run); source = where the
    re-run list comes from (printed in the heading)"""
    recs = {}
    for line in open(path):
        r = json.loads(line)
        recs[r['i']] = r
    rs = [recs[i] for i in sorted(recs)]
    print(f"RE-MEASUREMENT of {title} ({os.path.basename(path)}: {len(rs)} y)")
    print(f"  ({source}; certify3 re-runs certify2 first on every y; "
          f"{-(-len(rs) // CHUNK)} sequential")
    print("  chunk processes of 50 y, 60 s per y; strict tower binding, no engine / atom shortcuts, witnesses minimised")
    print("  and every certificate re-checked by the twin; 'witnesses' = distinct minimised witnesses per y)")
    st = collections.Counter(r['status'] for r in rs)
    print(f"  status: {dict(sorted(st.items()))}")
    anomalies = [r for r in rs if r.get('route') not in (None, 'templates')]
    print(f"  certified by certify2 already (should be 0): {len(anomalies)}")
    ok = [r for r in rs if r['status'] == 'ok']
    for label, sel in (('q = 2', lambda r: r.get('q') == 2), ('q >= 3', lambda r: (r.get('q') or 0) >= 3)):
        tot = [r for r in rs if sel(r)]
        print(f"  {label}: certified {sum(1 for r in tot if r['status'] == 'ok')} of {len(tot)}")
    print(f"  by route (via): {dict(sorted(collections.Counter(r['via'] for r in ok).items()))}")
    print(f"  by leaves: " + ", ".join(f"{n}: {sum(1 for r in ok if r['n'] == n)} of {sum(1 for r in rs if r['n'] == n)}"
                                       for n in sorted(set(r['n'] for r in rs))))
    print(f"  witnesses per certified y: {dict(sorted(collections.Counter(len(r['witnesses']) for r in ok).items()))}")
    ws = [w for r in ok for w in r['witnesses']]
    print(f"  template-set sizes |Ts| per witness use: {dict(sorted(collections.Counter(w['nT'] for w in ws).items()))}")
    print(f"  N per witness use: {dist([w['N'] for w in ws])}")
    print(f"  |Ts| x N per witness use: {dist([w['nT'] * w['N'] for w in ws])}")
    print(f"  entry n0 per witness use: {dist([w['n0'] for w in ws])}")
    print(f"  sum |Ts| x N per certified y: {dist([sum(w['nT'] * w['N'] for w in r['witnesses']) for r in ok])}")
    stats = collections.Counter()
    for r in rs:
        stats.update(r.get('stats', {}))
    print(f"  oracle activity (summed): {dict(sorted(stats.items()))}")
    print(f"  seconds per y: {dist([r['sec'] for r in rs])}; peak RSS (MB) per chunk process: max {max(r['rss'] for r in rs)}")
    gain = len(ok)
    print(f"CENSUS (<= 12 leaves): {base_label} {base:,} + templates {gain} = {base + gain:,} of 33,101 "
          f"({100 * (base + gain) / 33101:.2f} %); uncovered {33101 - base - gain}")

RERUN235 = os.path.join(HERE, 'stage438_rerun235.jsonl')

def share_summary(path=RERUN235):
    """Stage 438: summarise_rerun over the 235 re-run (Stage 437's census 32,866 is the base: its 332 stay certified,
    the share mode only adds witnesses), each certified y with its stage437_rerun567.jsonl index, and the witness
    ranges (Python twin only)"""
    summarise_rerun(path, "the 235 y uncovered by Stage 437, under the share mode", 32534 + 332, "Stage 437",
                    "Stage 437's 'fail' rows, stage438_list235.txt, through 12 leaves")
    ok = [json.loads(line) for line in open(path)]
    ok = sorted((r for r in ok if r['status'] == 'ok'), key=lambda r: r['i'])
    print(f"  certified: {len(ok)}; stage437_rerun567.jsonl 'i' (i437): "
          f"{sorted((r.get('i437') for r in ok), key=lambda v: (v is None, v or 0))}")
    print("  per certified y: the witnesses (|Ts|, N, n0, accepted extractor mode); 'old' = every witness from a")
    print("  Stage 437 mode (pos / d2 / d3m5 / m8), 'share' = every witness from the share mode, 'mixed' = both")
    for r in ok:
        modes = {w.get('mode') == 'share' for w in r['witnesses']}
        kind = 'mixed' if len(modes) == 2 else 'share' if True in modes else 'old'
        print(f"    i437 {r.get('i437', '-')!s:>3} (list i {r['i']:3d}) q={r['q']} via {r['via']} {kind}: "
              f"{[(w['nT'], w['N'], w['n0'], w.get('mode')) for w in r['witnesses']]} {r['y']}")
    ws = [w for r in ok for w in r['witnesses']]
    for k in ('nT', 'N', 'n0'):
        print(f"  witness {k} range: {min(w[k] for w in ws)}..{max(w[k] for w in ws)} over {len(ws)} witness uses"
              if ws else f"  witness {k} range: -")

RERUN224 = os.path.join(HERE, 'stage439_rerun224.jsonl')

def closed_summary(path=RERUN224):
    """Stage 439: summarise_rerun over the 224 re-run (Stage 438's census 32,877 is the base: the closed route runs
    only after direct fails, so the 343 of Stages 437-438 keep their routes), each certified y with its i437, q,
    certificate depth, witness count and rule tags, and the witness statistics (Python twin only)"""
    # base = Stage 438's census: the Stage 436 base 32,534 + Stage 437's 332 + Stage 438's 11 = 32,877
    summarise_rerun(path, "the 224 y uncovered by Stage 438, under the closed route", 32534 + 332 + 11, "Stage 438",
                    "Stage 438's 'fail' rows, stage439_list224.txt, through 12 leaves")
    rs = [json.loads(line) for line in open(path)]
    ok = sorted((r for r in rs if r['status'] == 'ok'), key=lambda r: r['i'])
    print(f"  certified: {len(ok)}; stage437_rerun567.jsonl 'i' (i437): "
          f"{sorted((r.get('i437') for r in ok), key=lambda v: (v is None, v or 0))}")
    print(f"  by q: {dict(sorted(collections.Counter(r['q'] for r in ok).items()))} certified of "
          f"{dict(sorted(collections.Counter(r.get('q') for r in rs if r.get('q') is not None).items()))}")
    print(f"  certificate depth: {dict(sorted(collections.Counter(r.get('cdepth') for r in ok).items()))}")
    print("  per certified y: i437, list i, q, via, certificate depth, witnesses, rule tags, the witnesses (|Ts|, N, n0)")
    for r in ok:
        print(f"    i437 {r.get('i437', '-')!s:>3} (list i {r['i']:3d}) q={r['q']} via {r['via']} depth {r.get('cdepth')} "
              f"wit {len(r['witnesses'])} tags {','.join(r.get('tags', []))}: "
              f"{[(w['nT'], w['N'], w['n0']) for w in r['witnesses']]} {r['y']}")
    ws = [(r, w) for r in ok for w in r['witnesses']]
    for k in ('nT', 'N', 'n0'):
        print(f"  witness {k} range: {min(w[k] for _, w in ws)}..{max(w[k] for _, w in ws)} over {len(ws)} witness uses"
              if ws else f"  witness {k} range: -")
    if ws:
        r, w = max(ws, key=lambda rw: (rw[1]['nT'] * rw[1]['N'], rw[1]['n0']))
        print(f"  heaviest witness (|Ts| x N, n0 tiebreak): |Ts| = {w['nT']}, N = {w['N']}, n0 = {w['n0']} "
              f"(|Ts| x N = {w['nT'] * w['N']}), i437 {r.get('i437', '-')} q={r['q']} {r['y']}")
    print(f"  no witness (Stage 434 rules only): {sum(1 for r in ok if not r['witnesses'])} of {len(ok)}")

def main():
    yt = C.ys_table()
    print(f"{len(yt)} distinct trailing arguments over {sum(n for _, n in yt)} open terms (certify3 routes)")
    routes = collections.Counter()
    for i, (ystr, n) in enumerate(yt):
        r = certify3(ystr)
        routes[r['route']] += 1
    print(f"routes: {dict(sorted(routes.items(), key=lambda kv: str(kv[0])))}")
    print("template-route examples (certify2 fails; certify3 succeeds):")
    for ystr in Y_TEMPLATES:
        reset_caches()
        r = certify3(ystr)
        print(f"  q={r['q']} route {r['route']} via {r['via']} witnesses {len(r['witnesses'])} {ystr}")
        for w in r['witnesses']:
            print(f"    witness |Ts| = {len(w['Ts'])} N = {w['N']} n0 = {w['n0']} m = {w['m']}")
    if os.path.exists(RERUN):
        summarise_rerun()

if __name__ == '__main__':
    # Stage 441: the lazily imported stage440_ctx / stage441_unfold import stage437_templates; run as a script, that
    # would be a second copy of this module (its own WITNESSES, STATS, _WIT); alias it to this one
    sys.modules.setdefault('stage437_templates', sys.modules[__name__])
    if len(sys.argv) >= 3 and sys.argv[1] in ('census', 'census-e'):
        if sys.argv[1] == 'census-e':                   # Stage 441: no template witnesses (raw_witness -> None)
            WITNESSES[0] = False
        census(int(sys.argv[2]), lambda n, t: print(
            f"n={n:2d} {dict(sorted((k, v) for (m, k), v in t.items() if m == n))}", flush=True))
    elif len(sys.argv) >= 3 and sys.argv[1] == 'rerun567':
        rerun567(int(sys.argv[2]), sys.argv[3] if len(sys.argv) >= 4 else None,
                 sys.argv[4] if len(sys.argv) >= 5 else None)
    elif len(sys.argv) >= 2 and sys.argv[1] == 'share-summary':
        share_summary()
    elif len(sys.argv) >= 2 and sys.argv[1] == 'closed-summary':
        closed_summary()
    elif len(sys.argv) >= 3 and sys.argv[1] == 'emit-examples':
        args, prefix = sys.argv[3:], 'yT'
        if '--ewitness' in args:                        # Stage 440: EWitness literals (plain and ctx witnesses)
            EWITNESS = True
            args = [a for a in args if a != '--ewitness']
        if args[:1] == ['--prefix']:
            if len(args) < 2:
                raise SystemExit("emit-examples PATH [--prefix P] [YS...]: --prefix needs a value")
            prefix, args = args[1], args[2:]
        emit_examples(sys.argv[2], args, prefix)
    else:
        main()
