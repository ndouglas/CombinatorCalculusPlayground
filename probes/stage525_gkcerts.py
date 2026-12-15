# Stage 525: Gross–Knuth certificates (R65 §1, review MJ1/MJ2) pinned in the kernel, a Python checker, and the emitter
# of the decide-checked Lean data `CombinatorCalculusPlayground/Universality/TwinGKCerts*.lean` (checked there by
# `TwinGK.gkBundleOK` / `gkBundleNeg`, `decide +kernel`; soundness `TwinGK.gkBundleOK_sound` → `XEFH0 σ t` at all nine
# good states, via `gkCertOK_sound`).
#
# A Gross–Knuth certificate for a term t is (k, [(σ, β_σ) for σ in GOOD]): the k-th Gross–Knuth iterate D = gkᵏ(t)
# (complete developments, `TwinGK.gkT` = `C45.GT.dev`) carries, at every good σ, a route β_σ read in the one-Y reading
# (`TwinRoute.extractG`) ending at a y-ended term. k is the first iterate at which all nine states have a route (by
# route persistence, `TwinGK.routeOK_iter_mono`, the routes found earlier are still routes at k).
#   find  — interned terms, the complete development on the DAG, and an exact route search (R: some token list leads
#           to a y-ended term; recursion over the token DAG), as in the reviewer's R65 code
#           (probes/prototypes/stage524/review_r65/rv.py, gk.py; not imported).
#   check — independent: D recomputed on tuples by a separate development, then Stage 517's `check(D, σ, [], β)` (own
#           one-Y reading, y-endedness, and extraction on fillings by sample ClsFH0(σ) fillers).
# Data: the committed fixture probes/stage525_gkcerts_fixture.json (provenance inside: the frontier list, C67, and the
# reviewer's Gross–Knuth census histograms as a cross-check); everything else is recomputed here.
# Populations: (a) the 11 N = 12 frontier terms of R65 (99 pairs; review MJ2: a strategy artefact, every one certified on
# a Gross–Knuth iterate); (b) the C67 counterexample S S S (S y) (S S S S) (review CR1); (c) every H-rejected one-Y term
# with N ≤ 9 leaves (Stage 517's population order; H-rejection by CertAut's M, as in the kernel's `CertAut.Hacc`).
# The kernel re-checks per entry that the term is the embedding of a one-hole context with one Y and is H-rejected
# (`TwinGK.rejOneY`), and, per N ≤ 9, that the certified terms are exactly the H-rejected members of `TwinGK.oneY N`
# (`TwinGK.coverOK`).
# Negative controls (every entry): neg_k — the iterate k - 1 (for k ≥ 1; the route fails at some σ there);
# neg_tok — the last token of the first route dropped (the result is not y-ended).
# CLI:  python3 probes/stage525_gkcerts.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage525_gkcerts.py check    (re-checks only; exit 1 on a failure)
#       python3 probes/stage525_gkcerts.py stats    (iterate histogram, D sizes)
import collections, json, os, sys

import stage517_routecert as R5

sys.setrecursionlimit(1000000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
GOOD = R5.GOOD
FIXTURE = os.path.join(HERE, 'stage525_gkcerts_fixture.json')


def load_fixture():
    return json.load(open(FIXTURE))


_FX = load_fixture()
FRONTIER = _FX['frontier']
C67 = _FX['c67']['t']
NMAX = 9
USAGE = 'usage: stage525_gkcerts.py emit|check|stats'


# ---------------- interned terms: 0 = S, 1 = y, app ids >= 2 ----------------
class Store:
    def __init__(self):
        self.F = [None, None]; self.X = [None, None]; self.idx = {}

    def app(self, f, x):
        k = (f, x); r = self.idx.get(k)
        if r is None:
            r = len(self.F); self.F.append(f); self.X.append(x); self.idx[k] = r
        return r

    def of_tuple(self, t):
        if t == 'S': return 0
        if t == 'y': return 1
        return self.app(self.of_tuple(t[0]), self.of_tuple(t[1]))

    def to_tuple(self, t):
        if t < 2: return 'Sy'[t]
        return (self.to_tuple(self.F[t]), self.to_tuple(self.X[t]))

    def isredex(self, t):
        F = self.F
        return t >= 2 and F[t] >= 2 and F[F[t]] >= 2 and F[F[F[t]]] == 0

    def dev(self, t, m):
        """the complete development (C45.GT.dev) on the DAG."""
        if t < 2: return t
        r = m.get(t)
        if r is None:
            F, X = self.F, self.X
            if self.isredex(t):
                dc = self.dev(X[t], m)
                r = self.app(self.app(self.dev(X[F[F[t]]], m), dc), self.app(self.dev(X[F[t]], m), dc))
            else:
                r = self.app(self.dev(F[t], m), self.dev(X[t], m))
            m[t] = r
        return r

    def size(self, t, m):
        if t < 2: return 1
        r = m.get(t)
        if r is None: r = m[t] = self.size(self.F[t], m) + self.size(self.X[t], m)
        return r

    def yspine(self, t):
        while t >= 2: t = self.X[t]
        return t == 1

    def rh(self, t):
        k = 0
        while t >= 2: t = self.X[t]; k += 1
        return k


class Reading:
    """the one-Y reading at σ (TwinRoute.headOkG / anchoredG / tokG) and the exact route search."""
    def __init__(self, S, sg):
        self.S = S; self.sg = sg; self.stm = {}; self.anm = {}; self.Rm = {}

    def st(self, t):
        if t < 2: return (0, self.sg)[t]
        r = self.stm.get(t)
        if r is None:
            r = self.stm[t] = R5.d(self.st(self.S.F[t]), self.st(self.S.X[t]))
        return r

    def headOk(self, f):
        if f < 2: return f == 0
        if self.S.F[f] == 0: return True
        return self.st(f) == 34

    def anchored(self, t):
        if t < 2: return True
        r = self.anm.get(t)
        if r is None: r = self.anm[t] = self.headOk(self.S.F[t]) and self.anchored(self.S.X[t])
        return r

    def toks(self, u):
        S = self.S; out = []
        if u < 2: return out
        f, c = S.F[u], S.X[u]
        if f == 0: out.append((('sc',), c))
        if f >= 2 and S.F[f] == 0: out += [(('s1',), S.X[f]), (('s2',), c)]
        if self.st(f) == 34: out += [(('nf',), f), (('na',), c)]
        if not S.yspine(u):
            v = c
            while True:
                if self.anchored(v): out.append((('node', S.rh(v)), v))
                if v < 2: break
                v = S.X[v]
        return out

    def R(self, t):
        """exact: some token list leads from t to a y-ended term (post-order over the token DAG; tokens strictly
        descend into subterms, so it terminates)."""
        if t in self.Rm: return self.Rm[t]
        if self.S.yspine(t): self.Rm[t] = True; return True
        self.Rm[t] = r = any(self.R(v) for _, v in self.toks(t))
        return r

    def route(self, t):
        beta = []
        while not self.S.yspine(t):
            for k, v in self.toks(t):
                if self.R(v): beta.append(k); t = v; break
            else: return None
        return beta


def find(s, maxit=40):
    """(k, {σ: β}, D as a tuple) for the term s (string or tuple)."""
    S = Store()
    t = S.of_tuple(R5.parse(s) if isinstance(s, str) else s)
    RD = {g: Reading(S, g) for g in GOOD}
    u = t; got = {}
    for k in range(maxit + 1):
        for g in GOOD:
            if g not in got and RD[g].R(u): got[g] = RD[g].route(u)
        if len(got) == len(GOOD):
            return k, got, S.to_tuple(u)
        u = S.dev(u, {})
        RD = {g: Reading(S, g) for g in GOOD}
    return None


# ---------------- checker side (own code, tuples) ----------------
def dev_t(t):
    if isinstance(t, str): return t
    if isinstance(t[0], tuple) and isinstance(t[0][0], tuple) and t[0][0][0] == 'S':
        a, b, c = t[0][0][1], t[0][1], t[1]
        dc = dev_t(c)
        return ((dev_t(a), dc), (dev_t(b), dc))
    return (dev_t(t[0]), dev_t(t[1]))


def gk_t(t, k):
    for _ in range(k): t = dev_t(t)
    return t


def check(t, k, routes, taus=None):
    """'ok' or the first failure: every good σ has a route on gkᵏ(t) passing Stage 517's check (no replay steps)."""
    if sorted(routes) != GOOD: return 'states'
    D = gk_t(t, k)
    for g in GOOD:
        r = R5.check(D, g, [], routes[g], taus)
        if r != 'ok': return '%s@%d' % (r, g)
    return 'ok'


def check_neg(t, k, routes):
    """'fails' iff the entry as given fails `TwinGK.gkEntryOK` (one σ without a y-ended route suffices)."""
    D = gk_t(t, k)
    for g in GOOD:
        if R5.check(D, g, [], routes[g], []) != 'ok': return 'fails'
    return 'passes'


# ---------------- populations ----------------
def pure(n, memo={}):
    """all pure-S terms with n leaves, in the order of `TwinGK.pureT`."""
    if n not in memo:
        memo[n] = ['S'] if n == 1 else [(a, b) for i in range(1, n) for a in pure(i) for b in pure(n - i)]
    return memo[n]


def oneY(n, memo={}):
    """all terms with n leaves and exactly one y, the others S, in the order of `TwinGK.oneYT`."""
    if n not in memo:
        out = ['y'] if n == 1 else []
        for i in range(1, n):
            out += [(a, b) for a in oneY(i) for b in pure(n - i)]
            out += [(a, b) for a in pure(i) for b in oneY(n - i)]
        memo[n] = out
    return memo[n]


def rejected(n):
    return [t for t in oneY(n) if not R5.hacc(t)]


# ---------------- entries ----------------
def entry(t):
    """dict(t, k, routes) for the term t (tuple)."""
    r = find(t)
    if r is None: raise ValueError('no certificate within the iterate cap: %s' % R5.show(t))
    k, got, _ = r
    return dict(t=t, k=k, routes=got)


def populations(nmax=NMAX):
    """{'frontier': [...], 'c67': [...], 1: [...], …, nmax: [...]} (entries, population order)."""
    P = {'frontier': [entry(R5.parse(s)) for s in FRONTIER], 'c67': [entry(R5.parse(C67))]}
    for n in range(1, nmax + 1):
        P[n] = [entry(t) for t in rejected(n)]
    return P


def neg_k(e):
    return dict(e, k=e['k'] - 1)


def neg_tok(e):
    r = dict(e['routes']); r[GOOD[0]] = r[GOOD[0]][:-1]
    return dict(e, routes=r)


NEG_TOK_STEP = 10


def negatives(L, every_tok=1):
    """neg_k on every entry with k ≥ 1; neg_tok on every `every_tok`-th entry with a nonempty first route."""
    nk = [neg_k(e) for e in L if e['k'] >= 1]
    nt = [neg_tok(e) for e in L[::every_tok] if e['routes'][GOOD[0]]]
    return nk, nt


def run_checks(P, taus_stride=1):
    """Counter per population: check (fill comparison on every `taus_stride`-th entry) and negatives."""
    res = {}
    for key, L in P.items():
        res[key] = collections.Counter(check(e['t'], e['k'], e['routes'], None if i % taus_stride == 0 else [])
                                       for i, e in enumerate(L))
        nk, nt = negatives(L, 1 if key in ('frontier', 'c67') else NEG_TOK_STEP)
        res[(key, 'neg')] = collections.Counter(check_neg(e['t'], e['k'], e['routes']) for e in nk + nt)
    return res


def passed(res):
    for k, c in res.items():
        if isinstance(k, tuple):
            if set(c) - {'fails'}: return False
        elif set(c) != {'ok'}: return False
    return True


# ---------------- Lean emission ----------------
MOD = 'CombinatorCalculusPlayground.Universality.'
CHUNK = 100
PER_FILE = 1000


def lean_tok(k):
    return '.node %d' % k[1] if k[0] == 'node' else '.' + k[0]


def lean_entry(e):
    return '(%s, %d, [%s])' % (R5.lean_tm(e['t']), e['k'], ', '.join(
        '(%d, [%s])' % (g, ', '.join(lean_tok(k) for k in e['routes'][g])) for g in GOOD))


def chunks(L, n=CHUNK):
    return [L[i:i + n] for i in range(0, len(L), n)]


def header(title, note, imports):
    return ('-- generated by probes/stage525_gkcerts.py emit; do not edit by hand\n'
            '--! # Stage 525: %s\n%s\n%s\n\nset_option Elab.async false\n\nnamespace TwinGKCerts\n\n'
            'open C45 (Tm)\nopen TwinGK (GKCert gkBundleOK gkBundleNeg)\nopen TwinRoute.Lit\n'
            % (title, '\n'.join('-- ' + l for l in note), '\n'.join('import ' + m for m in imports)))


def bundle(nm, L, neg=False):
    chk = 'gkBundleNeg' if neg else 'gkBundleOK'
    return ['/-- %s (%d%s). -/' % (nm, len(L), ', negative controls' if neg else ''),
            'def %s : List GKCert := [\n  %s]\n' % (nm, ',\n  '.join(lean_entry(e) for e in L)),
            'theorem %s_ok : %s %s = true := by decide +kernel\n' % (nm, chk, nm)]


FRONTIER_EXTRA = '''/-- **the 99 frontier pairs** [kernel] (R65 review MJ2): each of the 11 terms of `frontier` is an H-rejected one-`Y`
term, final-hit exposed at all nine good states. That `frontier` is the submitted report's N = 12 frontier is a fixture
fact [checked against `probes/prototypes/stage524/review_r65/frontier11.txt`, Stage 525 review]; the kernel pins its
leaf count and iterates (`frontier_shape`). -/
theorem frontier_exposed : ∀ e ∈ frontier, TwinGK.rejOneY e.1 = true ∧ ∀ σ ∈ TwinGK.good, TwinFinalHit.XEFH0 σ e.1 :=
  TwinGK.gkBundleOK_sound frontier_ok

/-- the frontier list is R65's: 11 terms with 12 leaves, the hardest certified on the 10th Gross–Knuth iterate. -/
theorem frontier_shape : frontier.length = 11 ∧ frontier.all (fun e => TwinGK.leavesT e.1 == 12) = true ∧
    frontier.map (fun e => e.2.1) = [3, 4, 3, 3, 4, 9, 5, 10, 2, 6, 6] := by decide

/-- **C67's counterexample is exposed on a Gross–Knuth iterate** [kernel] (review CR1; `TwinGK.C67.bcore` pins the
B-core reduct). -/
theorem c67_exposed : c67.map Prod.fst = [TwinGK.C67.t] ∧
    ∀ e ∈ c67, TwinGK.rejOneY e.1 = true ∧ ∀ σ ∈ TwinGK.good, TwinFinalHit.XEFH0 σ e.1 :=
  ⟨rfl, TwinGK.gkBundleOK_sound c67_ok⟩
'''


def build(P):
    """the generated files (path → text) and the pin list; each file imports the previous one (one at a time)."""
    files = {}; pins = []
    prev = [MOD + 'TwinGK']
    # frontier + C67
    body = [header('Gross–Knuth certificates: R65\'s N = 12 frontier (99 pairs) and the C67 counterexample',
                   ['`gkBundleOK`: per term one Gross–Knuth iterate k and a route at each of the nine good states on',
                    'gkᵏ(t) (`TwinGK.gkEntryOK`), and the term is an H-rejected one-Y term (`TwinGK.rejOneY`); soundness',
                    '`TwinGK.gkBundleOK_sound`. Negative controls (`gkBundleNeg`, every entry fails): neg_k (iterate',
                    'k - 1) and neg_tok (last token of the σ = 22 route dropped).'], prev)]
    oks = []
    for nm, L in (('frontier', P['frontier']), ('c67', P['c67'])):
        body += bundle(nm, L); oks.append(nm + '_ok')
        nk, nt = negatives(L)
        if nk: body += bundle(nm + '_neg_k', nk, True); oks.append(nm + '_neg_k_ok')
        body += bundle(nm + '_neg_tok', nt, True); oks.append(nm + '_neg_tok_ok')
    body.append(FRONTIER_EXTRA)
    oks += ['frontier_exposed', 'frontier_shape', 'c67_exposed']
    files['TwinGKCertsFrontier'] = '\n'.join(body + ['end TwinGKCerts\n'])
    pins.append(('TwinGKCertsFrontier', oks))
    prev = [MOD + 'TwinGKCertsFrontier']
    # the census slice, N = 1..NMAX
    names = {}
    groups = [('Le8', [n for n in range(1, 9) if n in P])] + [(str(n), [n]) for n in range(9, NMAX + 1) if n in P]
    for tag, ns in groups:
        allc = [(n, c) for n in ns for c in chunks(P[n])]
        for f, part in enumerate(chunks(allc, PER_FILE // CHUNK)):
            nm = 'TwinGKCertsN%s%s' % (tag, '' if len(allc) <= PER_FILE // CHUNK else chr(ord('a') + f))
            body = [header('Gross–Knuth certificates for every H-rejected one-Y term with N = %s leaves%s' % (
                            ', '.join(str(n) for n in ns), '' if nm[-1].isdigit() or nm.endswith('Le8') else ', part ' + nm[-1]),
                           ['`gkBundleOK` per chunk (kernel per certificate); that the chunks are exactly the H-rejected',
                            'one-Y terms with N leaves is checked in `TwinGKCertsCover` (`TwinGK.coverOK`).'], prev)]
            oks = []
            for n, c in part:
                i = len(names.setdefault(n, []))
                cn = 'n%d_%d' % (n, i); names[n].append(cn)
                body += bundle(cn, c); oks.append(cn + '_ok')
            files[nm] = '\n'.join(body + ['end TwinGKCerts\n'])
            pins.append((nm, oks))
            prev = [MOD + nm]
    # negatives for the census slice
    body = [header('negative controls for the census Gross–Knuth certificates',
                   ['neg_k: every entry with k ≥ 1 at the iterate k - 1 (some good state has no route there);',
                    'neg_tok: every %d-th entry with the last token of its σ = 22 route dropped. `gkBundleNeg`: every' % NEG_TOK_STEP,
                    'entry fails `TwinGK.gkEntryOK`.'], prev)]
    oks = []
    for tag, ns in groups:
        nk = []; nt = []
        for n in ns:
            a, b = negatives(P[n], NEG_TOK_STEP); nk += a; nt += b
        for i, c in enumerate(chunks(nk)):
            body += bundle('neg_k_%s_%d' % (tag, i), c, True); oks.append('neg_k_%s_%d_ok' % (tag, i))
        for i, c in enumerate(chunks(nt)):
            body += bundle('neg_tok_%s_%d' % (tag, i), c, True); oks.append('neg_tok_%s_%d_ok' % (tag, i))
    files['TwinGKCertsNeg'] = '\n'.join(body + ['end TwinGKCerts\n'])
    pins.append(('TwinGKCertsNeg', oks))
    prev = [MOD + 'TwinGKCertsNeg']
    # coverage
    body = [header('coverage: the certified terms are every H-rejected one-Y term with N ≤ %d leaves' % NMAX,
                   ['`TwinGK.coverOK n`: the H-rejected members of `TwinGK.oneYT n` (every one-Y term with n leaves,',
                    '`TwinGK.mem_enum`) are exactly the certified terms, in order; with the chunk theorems this gives',
                    '`c61_le%d`: every H-rejected one-Y term with at most %d leaves has a flat certificate (C61) at all nine' % (NMAX, NMAX),
                    'good states, and `gk_le%d` its consequence XEFH0 (kernel; no Python in the statements).' % NMAX], prev)]
    oks = []
    for n in range(1, NMAX + 1):
        cs = names[n]
        body.append('/-- every certified term with %d leaves (%d). -/' % (n, len(P[n])))
        body.append('def all%d : List GKCert := %s\n' % (n, ' ++ '.join(cs)))
        if len(cs) == 1:
            body.append('theorem all%d_ok : gkBundleOK all%d = true := %s_ok\n' % (n, n, cs[0]))
        else:
            body.append('theorem all%d_ok : gkBundleOK all%d = true := by\n  simp only [all%d, TwinGK.gkBundleOK_append, %s, Bool.and_self]\n'
                        % (n, n, n, ', '.join(c + '_ok' for c in cs)))
        body.append('theorem cover%d : TwinGK.coverOK %d (all%d.map Prod.fst) = true := by decide +kernel\n' % (n, n, n))
        oks += ['all%d_ok' % n, 'cover%d' % n]
    cases = '\n'.join('  · exact TwinGK.all_of_cover all%d_ok cover%d h1 h h2' % (n, n) for n in range(1, NMAX + 1))
    body.append('''/-- **every H-rejected one-`Y` term with at most %d leaves is final-hit exposed at all nine good states** [kernel]:
a Gross–Knuth certificate per term (`all*_ok`), coverage of the enumeration (`cover*`, `TwinGK.mem_enum`). -/
theorem gk_le%d {t : Tm} (h1 : TwinGK.oneYP t = true) (hn : TwinGK.leavesT t ≤ %d)
    (h2 : CertAut.Hacc (C45.back t) = false) : ∀ σ ∈ TwinGK.good, TwinFinalHit.XEFH0 σ t := by
  have hp := TwinGK.leavesT_pos t
  rcases (show %s by omega) with %s
%s
''' % (NMAX, NMAX, NMAX, ' ∨ '.join('TwinGK.leavesT t = %d' % n for n in range(1, NMAX + 1)),
       ' | '.join('h' for _ in range(NMAX)), cases))
    oks.append('gk_le%d' % NMAX)
    cases2 = cases.replace('TwinGK.all_of_cover', 'TwinGK.cert_of_cover')
    body.append('''/-- **C61 for every H-rejected one-`Y` term with at most %d leaves** [kernel] (Stage 525 review m1): at every good
state the term has a flat certificate (`∃ ps β, certOK σ t ps β = true`, C61 in the certificate form of notes §107);
`gk_le%d` is its consequence `XEFH0` (`certOK_sound`). -/
theorem c61_le%d {t : Tm} (h1 : TwinGK.oneYP t = true) (hn : TwinGK.leavesT t ≤ %d)
    (h2 : CertAut.Hacc (C45.back t) = false) : ∀ σ ∈ TwinGK.good, ∃ ps β, TwinRoute.certOK σ t ps β = true := by
  have hp := TwinGK.leavesT_pos t
  rcases (show %s by omega) with %s
%s
''' % (NMAX, NMAX, NMAX, NMAX, ' ∨ '.join('TwinGK.leavesT t = %d' % n for n in range(1, NMAX + 1)),
       ' | '.join('h' for _ in range(NMAX)), cases2))
    oks.append('c61_le%d' % NMAX)
    body.append('''/-- negative controls for coverage and H-rejection (Stage 525 review n1): dropping a certified term breaks `coverOK`,
an extra term breaks it, and `rejOneY` rejects an H-accepted term (`y S`), a two-`Y` term and a term with `Z`. -/
theorem cover_neg : TwinGK.coverOK %d (all%d.tail.map Prod.fst) = false ∧
    TwinGK.coverOK 5 ((all5 ++ all5.take 1).map Prod.fst) = false ∧
    TwinGK.rejOneY (a y s) = false ∧ TwinGK.rejOneY (a (a s y) y) = false ∧ TwinGK.rejOneY (a (a s y) (.c false)) = false := by
  decide +kernel
''' % (NMAX, NMAX))
    oks.append('cover_neg')
    files['TwinGKCertsCover'] = '\n'.join(body + ['end TwinGKCerts\n'])
    pins.append(('TwinGKCertsCover', oks))
    # pins
    pin = ['-- generated by probes/stage525_gkcerts.py emit; do not edit by hand',
           '--! # Stage 525: axiom pins for the decide-checked Gross–Knuth bundles (TwinGKCerts*.lean)',
           'import ' + MOD + 'TwinGKCertsCover', '']
    for _, oks in pins:
        for o in oks:
            ax = PIN_AX.get(o.split('_')[0] if o.startswith(('frontier_exposed', 'c67_exposed', 'gk_le', 'c61_le')) else o, '[propext]')
            pin.append("/-- info: 'TwinGKCerts.%s' depends on axioms: %s -/" % (o, ax))
            pin.append('#guard_msgs in #print axioms TwinGKCerts.%s' % o)
    files['TwinGKCertsPins'] = '\n'.join(pin) + '\n'
    return {os.path.join(U, nm + '.lean'): txt for nm, txt in files.items()}


PIN_AX = {'frontier': '[propext, Quot.sound]', 'c67': '[propext, Quot.sound]', 'gk': '[propext, Quot.sound]',
          'c61': '[propext, Quot.sound]'}


def stats(P):
    for key, L in P.items():
        h = collections.Counter(e['k'] for e in L)
        print(key, len(L), 'iterates', sorted(h.items()), flush=True)


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check', 'stats'): print(USAGE); return 2
    P = populations()
    if argv[1] == 'stats': stats(P); return 0
    res = run_checks(P)
    for k, c in res.items(): print(k, dict(c), flush=True)
    if not passed(res): return 1
    if argv[1] == 'emit':
        for path, text in build(P).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
