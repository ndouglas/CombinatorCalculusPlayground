# Stage 517: flat final-hit certificates (R61 §2.4–2.5) for one-Y terms, a Python checker, and the emitter of the
# decide-checked Lean data `CombinatorCalculusPlayground/Universality/TwinRouteCerts*.lean` (checked there by
# `TwinRoute.certsNewOK` / `certsPAOK` with `decide +kernel`; soundness `TwinRoute.certOK_sound`).
#
# A certificate for (t, σ) is (ps, β): redex paths ps (0 = function, 1 = argument) replayed from t to a reduct D (R₀:
# S-steps, y inert) and a token list β read on D in the one-Y reading at σ (st y = σ; headOk y = false; a `node j`
# token only on an S-ended anchored right-spine node), ending at a y-ended E.
#   find   — the focused search of R61's prototype (`probes/prototypes/stage516/flatcert.py`): tokens of the one-Y
#            reading, head reduction of the current region or of the topmost redex spine on its right spine; the
#            whole token list is re-read on the final D, so every certificate is flat.
#   check  — own replay, own one-Y reading (separate st / headOk code from `find`), y-endedness, and extraction with
#            SpineBottom's pure semantics on fillings fill(τ, D) by sample normal ClsFH0 fillers τ (≤ 11 leaves).
# Selection (`select`): every hv2fix-only term (probes/stage517_hv2fix.txt) at N = 8 and 9 at all nine good states
# (27 + 288 pairs; all already in P*A, emitted as regression chunks), the 45 N = 10 hv2fix-only pairs whose certificate
# has reductions (R61 §2.5), and EVERY H-rejected one-Y pair at N = 8, 9, 10 that is not in P*A at its state (the
# "new" pairs). P*A membership is computed by Lean (`SpineHole.pA`, CLI `pastar-script` / `pastar-parse`) and stored
# in probes/stage517_pastar.txt; the kernel re-checks it per chunk (`TwinRoute.certsNewOK`).
# The BEKW table and CertAut's M are parsed from the Lean sources (HnfAut.lean, CertAut.lean).
# CLI:  python3 probes/stage517_routecert.py emit      (writes the Lean files, incl. the pin file TwinRouteCertsPins)
#       python3 probes/stage517_routecert.py check     (re-checks the selection; exit 1 on a failure)
#       python3 probes/stage517_routecert.py pastar-script OUT.lean ; lake env lean OUT.lean > out.txt ;
#       python3 probes/stage517_routecert.py pastar-parse out.txt   (regenerates stage517_pastar.txt)
import os, re, sys, collections

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
GOOD = [22, 23, 24, 25, 28, 29, 30, 32, 33]
CHUNK = 100          # certificates per decide bundle
USAGE = ('usage: stage517_routecert.py emit|check  |  pastar-script OUT.lean  |  pastar-parse LEAN_OUTPUT\n'
         '  (P*A table: pastar-script, then `lake env lean OUT.lean > out.txt`, then pastar-parse out.txt)')


# ---------------- tables (from the Lean sources) ----------------
def load_bekw():
    src = open(os.path.join(U, 'HnfAut.lean')).read()
    i = src.index('def tab : List (List Nat) := ['); j = src.index('-- END tab', i)
    rows = re.findall(r'\[([0-9,\s]+)\]', src[i + len('def tab : List (List Nat) := ['):j])
    T = [[int(x) for x in r.split(',')] for r in rows]
    assert len(T) == 35 and all(len(r) == 35 for r in T)
    return T


def load_M():
    src = open(os.path.join(U, 'CertAut.lean')).read()
    i = src.index('def mrows : List Nat := ['); b = src[i + len('def mrows : List Nat := ['):]
    MR = [int(x) for x in re.findall(r'\d+', b[:b.index(']')])]
    assert len(MR) == 40
    return MR, int(re.search(r'def maccMask : Nat := (\d+)', src).group(1))


T = load_bekw()
MR, MACC = load_M()


def d(a, b):
    r = T[a] if a < len(T) else []
    return (r[b] if b < len(r) else 34) % 35


def md(a, c):
    return ((MR[a] if a < len(MR) else 0) >> (6 * c)) % 64


# ---------------- terms: 'S', 'y', (f, x) ----------------
def parse(s):
    st = [[]]
    for tk in s.replace('(', ' ( ').replace(')', ' ) ').split():
        if tk == '(': st.append([])
        elif tk == ')':
            it = st.pop(); t = it[0]
            for x in it[1:]: t = (t, x)
            st[-1].append(t)
        else: st[-1].append(tk)
    t = st[0][0]
    for x in st[0][1:]: t = (t, x)
    return t


def show(t):
    if isinstance(t, str): return t
    a = show(t[1])
    return show(t[0]) + ' ' + (a if isinstance(t[1], str) else '(' + a + ')')


def at(t, p):
    for i in p: t = t[i]
    return t


def put(t, p, u):
    if not p: return u
    return (put(t[0], p[1:], u), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], u))


def leaf(t):
    while isinstance(t, tuple): t = t[1]
    return t


def rh(t):
    k = 0
    while isinstance(t, tuple): t = t[1]; k += 1
    return k


def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])


def contract(r):
    (((_, a), b), c) = r
    return ((a, c), (b, c))


# ---------------- population: H-rejected one-Y terms with N leaves ----------------
def mval(t):
    if t == 'S': return 0
    if t == 'y': return 1
    return md(mval(t[0]), mval(t[1]))


def hacc(t):
    return (MACC >> mval(t)) % 2 == 1


def shapes(n, memo={}):
    if n not in memo:
        memo[n] = ['.'] if n == 1 else [(a, b) for i in range(1, n) for a in shapes(i) for b in shapes(n - i)]
    return memo[n]


def _fill_shape(sh, ypos, ctr):
    if sh == '.':
        ctr[0] += 1
        return 'y' if ctr[0] - 1 == ypos else 'S'
    return (_fill_shape(sh[0], ypos, ctr), _fill_shape(sh[1], ypos, ctr))


def population(n):
    out = []
    for sh in shapes(n):
        for yp in range(n):
            t = _fill_shape(sh, yp, [0])
            if not hacc(t): out.append(t)
    return out


# ---------------- search side ----------------
class Sg:
    def __init__(self, sg): self.sg = sg; self.m = {}

    def st(self, t):
        if t == 'S': return 0
        if t == 'y': return self.sg
        r = self.m.get(t)
        if r is None: r = self.m[t] = d(self.st(t[0]), self.st(t[1]))
        return r

    def headOk(self, f):
        if f == 'S': return True
        if f == 'y': return False
        if f[0] == 'S': return True
        return self.st(f) == 34

    def anchored(self, t):
        while isinstance(t, tuple):
            if not self.headOk(t[0]): return False
            t = t[1]
        return True

    def toks(self, u):
        out = []
        if isinstance(u, tuple) and leaf(u) == 'S':
            v = u[1]; k = 1
            while True:
                if self.anchored(v): out.append((('node', rh(v)), [1] * k))
                if not isinstance(v, tuple): break
                v = v[1]; k += 1
        if isinstance(u, tuple):
            f, c = u
            if f == 'S': out.append((('sc',), [1]))
            if isinstance(f, tuple) and f[0] == 'S': out += [(('s1',), [0, 1]), (('s2',), [1])]
            if self.st(f) == 34: out += [(('nf',), [0]), (('na',), [1])]
        return out


def redex_path(u):
    h = u; n = 0
    while isinstance(h, tuple): h = h[0]; n += 1
    return [0] * (n - 3) if h == 'S' and n >= 3 else None


def spine_redex(u):
    k = 1; v = u[1] if isinstance(u, tuple) else None
    while isinstance(v, tuple):
        rp = redex_path(v)
        if rp is not None: return [1] * k + rp
        v = v[1]; k += 1
    return None


def find(t, sg, budget=4000, maxred=60):
    """(steps, beta) or None."""
    S = Sg(sg); seen = set(); cnt = [0]

    def go(D, p, beta, steps, nred):
        cnt[0] += 1
        if cnt[0] > budget: return None
        key = (D, tuple(p))
        if key in seen: return None
        seen.add(key)
        u = at(D, p)
        if leaf(u) == 'y': return (steps, beta)
        for tk, rel in S.toks(u):
            r = go(D, p + rel, beta + [tk], steps, nred)
            if r: return r
        if nred < maxred:
            rps = ([redex_path(u)] if redex_path(u) is not None else []) + \
                  ([spine_redex(u)] if isinstance(u, tuple) and spine_redex(u) is not None else [])
            for rp in rps:
                q = p + rp
                D2 = put(D, q, contract(at(D, q)))
                if size(D2) > 3000: continue
                r = go(D2, p, beta, steps + [q], nred + 1)
                if r: return r
        return None
    return go(t, [], [], [], 0)


# ---------------- checker side (own code) ----------------
def replay(t, steps):
    for q in steps:
        try:
            r = at(t, q)
        except (TypeError, IndexError):
            return None
        if not (isinstance(r, tuple) and isinstance(r[0], tuple) and isinstance(r[0][0], tuple) and r[0][0][0] == 'S'):
            return None
        t = put(t, q, contract(r))
    return t


def node_at(j, t):
    while True:
        if rh(t) == j: return t
        if not isinstance(t, tuple): return None
        t = t[1]


def tok(k, t, stf, headOk, sended):
    """SpineBottom.tok with a pluggable st / headOk; `sended` demands an S-ended node (the one-Y reading)."""
    if k[0] == 'node':
        n = node_at(k[1], t)
        if n is None or (sended and leaf(n) != 'S'): return None
        m = n
        while isinstance(m, tuple):
            if not headOk(m[0]): return None
            m = m[1]
        return n if m != 'K' else None
    if not isinstance(t, tuple): return None
    f, c = t
    if k[0] == 'sc': return c if f == 'S' else None
    if k[0] in ('s1', 's2'):
        if isinstance(f, tuple) and f[0] == 'S': return f[1] if k[0] == 's1' else c
        return None
    if k[0] in ('nf', 'na'):
        return (f if k[0] == 'nf' else c) if stf(f) == 34 else None
    raise ValueError(k)


def extract(beta, t, stf, headOk, sended):
    for k in beta:
        t = tok(k, t, stf, headOk, sended)
        if t is None: return None
    return t


def st_y(sg):
    def f(t):
        if t == 'S': return 0
        if t == 'y': return sg
        return d(f(t[0]), f(t[1]))
    return f


def headOk_y(sg):
    stf = st_y(sg)

    def f(h):
        if h == 'S' or h == 'y': return h == 'S'
        if h[0] == 'S': return True
        return stf(h) == 34
    return f


def st_pure(t, m={}):
    if t == 'S': return 0
    r = m.get(t)
    if r is None: r = m[t] = d(st_pure(t[0]), st_pure(t[1]))
    return r


def headOk_pure(f):
    if f == 'S': return True
    if isinstance(f, tuple) and f[0] == 'S': return True
    if isinstance(f, tuple) and isinstance(f[0], tuple): return st_pure(f) == 34
    return False


def fill(tau, t):
    if t == 'y': return tau
    if isinstance(t, str): return t
    return (fill(tau, t[0]), fill(tau, t[1]))


def normals(n, memo={}):
    if n not in memo:
        out = ['S'] if n == 1 else []
        if n >= 2: out += [('S', x) for x in normals(n - 1)]
        for i in range(1, n - 1):
            for x in normals(i):
                for y in normals(n - 1 - i): out.append((('S', x), y))
        memo[n] = out
    return memo[n]


def fillers(sg, per=6, nmax=11, memo={}):
    """sample of ClsFH0 sg: normal pure-S, anchored, st = sg, one per (shape kind, right-spine height)."""
    if sg in memo: return memo[sg]
    out = []; seen = set()
    for n in range(1, nmax + 1):
        for t in normals(n):
            if st_pure(t) != sg or extract([('node', rh(t))], t, st_pure, headOk_pure, False) is None: continue
            kind = ('Su' if not isinstance(t[0], tuple) else 'Sab') if isinstance(t, tuple) else 'S'
            if (kind, rh(t)) not in seen:
                seen.add((kind, rh(t))); out.append(t)
            if len(out) >= per: break
        if len(out) >= per: break
    memo[sg] = out
    return out


def check(t, sg, steps, beta, taus=None):
    """'ok' or the first failure; `taus` overrides the filler sample (tests use it to show the filling comparison is live)."""
    D = replay(t, steps)
    if D is None: return 'bad_steps'
    E = extract(beta, D, st_y(sg), headOk_y(sg), True)
    if E is None: return 'extract_fail'
    if leaf(E) != 'y': return 'not_y_ended'
    for tau in (fillers(sg) if taus is None else taus):
        if extract(beta, fill(tau, D), st_pure, headOk_pure, False) != fill(tau, E): return 'fill_mismatch'
    return 'ok'


# ---------------- P*A table (computed by Lean: SpineHole.pA, via `lake env lean` on a generated #eval script) ----------------
PASTAR = os.path.join(HERE, 'stage517_pastar.txt')


def prefix(t):
    return 'S' if t == 'S' else 'y' if t == 'y' else '@' + prefix(t[0]) + prefix(t[1])


def pastar_script(path):
    """write a Lean script printing, per N and per population term (population order), the mask of good states
    (bit i = GOOD[i]) at which the term is in P*A (`SpineHole.pA σ t = true`)."""
    lines = ['import CombinatorCalculusPlayground.Universality.TwinRoute', '',
             'instance : Inhabited C45.Tm := ⟨.S⟩', '',
             'partial def preTm : List Char → C45.Tm × List Char',
             "  | '@' :: r => let (f, r1) := preTm r; let (x, r2) := preTm r1; (.app f x, r2)",
             "  | 'y' :: r => (.c true, r)",
             '  | _ :: r => (.S, r)',
             '  | [] => (.S, [])', '',
             'def goods : List Nat := [%s]' % ', '.join(map(str, GOOD)), '',
             'def maskOf (t : C45.Tm) : Nat :=',
             '  (goods.zip (List.range goods.length)).foldl',
             '    (fun acc (p : Nat × Nat) => if SpineHole.pA p.1 t then acc + 2 ^ p.2 else acc) 0', '',
             'def masks (s : String) : String :=',
             '  " ".intercalate ((s.splitOn " ").map fun w => toString (maskOf (preTm w.toList).1))', '']
    for n in (8, 9, 10):
        lines.append('#eval IO.println ("%d " ++ masks "%s")' % (n, ' '.join(prefix(t) for t in population(n))))
    open(path, 'w').write('\n'.join(lines) + '\n')


def pastar_parse(out_text):
    """Lean output -> PASTAR file text (one line per N: N then the masks)."""
    rows = [l.split() for l in out_text.splitlines() if l.strip() and l.split()[0] in ('8', '9', '10')]
    assert [r[0] for r in rows] == ['8', '9', '10'], 'unexpected Lean output'
    for r in rows: assert len(r) - 1 == len(population(int(r[0])))
    return ('# Stage 517: P*A membership (SpineHole.pA, evaluated by Lean) of the H-rejected one-Y population, in\n'
            '# population order; bit i of each mask = in P*A at GOOD[i] = %s. Generated by stage517_routecert.py pastar.\n'
            % GOOD) + '\n'.join(' '.join(r) for r in rows) + '\n'


def pastar_masks():
    out = {}
    for line in open(PASTAR):
        if line.startswith('#') or not line.strip(): continue
        r = line.split(); out[int(r[0])] = [int(x) for x in r[1:]]
    return out


def new_pairs(n):
    """(sg, t) for H-rejected one-Y terms with n leaves NOT in P*A at sg, population order within each sg."""
    P = population(n); M = pastar_masks()[n]
    assert len(M) == len(P)
    return [(sg, t) for i, sg in enumerate(GOOD) for t, m in zip(P, M) if not (m >> i) & 1]


# ---------------- selection ----------------
def hv2fix_terms():
    out = collections.defaultdict(list)
    for line in open(os.path.join(HERE, 'stage517_hv2fix.txt')):
        if line.startswith('#') or not line.strip(): continue
        n, s = line.rstrip('\n').split('\t')
        out[int(n)].append(parse(s))
    return out


def cert(t, sg):
    f = find(t, sg)
    if f is None: raise RuntimeError('no certificate for %s at %d' % (show(t), sg))
    return (sg, t, f[0], f[1])


def select():
    """groups: name -> list of (sg, t, steps, beta); every certificate found by `find`.
    hv8 / hv9: every hv2fix-only pair at N = 8 / 9 (all in P*A: regression data); hv10r: the 45 N = 10 hv2fix-only
    pairs whose certificate uses reductions (all outside P*A); new8 / new9 / new10: EVERY H-rejected one-Y pair at
    N = 8 / 9 / 10 that is not in P*A at its state (P*A table `stage517_pastar.txt`, re-checked by the kernel)."""
    hv = hv2fix_terms(); groups = collections.OrderedDict()
    groups['hv8'] = [cert(t, sg) for sg in GOOD for t in hv[8]]
    groups['hv9'] = [cert(t, sg) for sg in GOOD for t in hv[9]]
    groups['hv10r'] = [c for c in (cert(t, sg) for sg in GOOD for t in hv[10]) if c[2]]
    for n in (8, 9, 10):
        groups['new%d' % n] = [cert(t, sg) for sg, t in new_pairs(n)]
    return groups


# ---------------- Lean emission ----------------
def lean_tm(t):
    if t == 'S': return 's'
    if t == 'y': return 'y'
    return 'a %s %s' % (_paren(t[0]), _paren(t[1]))


def _paren(t):
    return lean_tm(t) if isinstance(t, str) else '(' + lean_tm(t) + ')'


def lean_path(p):
    return '[' + ', '.join('true' if i else 'false' for i in p) + ']'


def lean_tok(k):
    return '.node %d' % k[1] if k[0] == 'node' else '.' + k[0]


def lean_entry(t, steps, beta):
    return '(%s, [%s], [%s])' % (lean_tm(t), ', '.join(lean_path(p) for p in steps),
                                         ', '.join(lean_tok(k) for k in beta))


HEADER = '''-- generated by probes/stage517_routecert.py emit; do not edit by hand
--! # Stage 517 certificates: %s
-- Flat final-hit certificates (t, ps, β) (R61 §2.4), chunked, each chunk checked by `decide +kernel`:
-- `certsNewOK σ L` (every certificate passes `certOK` and every term is `emb C` for the one-hole context `C = back t`,
-- which is H-rejected and not in P*A at σ: `TwinRoute.certsNewOK_sound`) or, for regression chunks of terms already in P*A, `certsPAOK σ L`
-- (`TwinRoute.certsPAOK_sound`).
-- %s
import CombinatorCalculusPlayground.Universality.TwinRoute

set_option Elab.async false

namespace TwinRouteCerts

open C45 (Tm)
open SpineBottom (Tok)
open TwinRoute (certsNewOK certsNewOK_sound certsPAOK certsPAOK_sound)
open TwinRoute.Lit
'''


def emit_file(title, note, groups, states=GOOD):
    """groups: list of (name, mode, certs) with mode 'new' or 'pa'. Returns (text, [theorem names])."""
    out = [HEADER % (title, note)]
    oks = []
    for gname, mode, certs in groups:
        for sg in states:
            cs = [c for c in certs if c[0] == sg]
            for i in range(0, len(cs), CHUNK):
                ch = cs[i:i + CHUNK]
                nm = '%s_%d_%d' % (gname, sg, i // CHUNK)
                oks.append(nm + '_ok')
                out.append('/-- %s at σ = %d, chunk %d (%d certificates). -/' % (gname, sg, i // CHUNK, len(ch)))
                out.append('def %s : List (Tm × List (List Bool) × List Tok) := [\n  %s]\n' %
                           (nm, ',\n  '.join(lean_entry(c[1], c[2], c[3]) for c in ch)))
                if mode == 'new':
                    out.append('theorem %s_ok : certsNewOK %d %s = true := by decide +kernel\n' % (nm, sg, nm))
                    out.append('theorem %s_sound : ∀ e ∈ %s, TwinFinalHit.XEFH0 %d e.1 ∧ C45.emb (C45.back e.1) = e.1 ∧\n'
                               '    C45.countY e.1 = 1 ∧ CertAut.Hacc (C45.back e.1) = false ∧\n'
                               '    SpineHole.inPStarA %d (C45.back e.1) = false :=\n'
                               '  certsNewOK_sound %s_ok\n' % (nm, nm, sg, sg, nm))
                else:
                    out.append('theorem %s_ok : certsPAOK %d %s = true := by decide +kernel\n' % (nm, sg, nm))
                    out.append('theorem %s_sound : ∀ e ∈ %s, TwinFinalHit.XEFH0 %d e.1 ∧ SpineHole.pA %d e.1 = true :=\n'
                               '  certsPAOK_sound %s_ok\n' % (nm, nm, sg, sg, nm))
    out.append('end TwinRouteCerts\n')
    return '\n'.join(out), oks


SPLIT10 = [('a', [22, 23, 24]), ('b', [25, 28, 29]), ('c', [30, 32, 33])]


def files(groups=None):
    g = groups or select()
    out = {}; pins = []
    n8, n9 = len(g['hv8']), len(g['hv9'])
    text, oks = emit_file(
        'the hv2fix-only one-Y terms',
        'hv8 / hv9: all %d / %d hv2fix-only pairs at N = 8 / 9 at the nine good states. "hv2fix-only" is R59\'s C49 route\n'
        '-- label, not a hardness mark: every one of these pairs is already in P*A (regression chunks, `certsPAOK`).\n'
        '-- hv10r: the %d N = 10 hv2fix-only pairs whose certificate uses reductions (R61 §2.5; their interleaved hv2fix\n'
        '-- routes reduce after a `node` token, the flat certificates reduce first); all outside P*A (`certsNewOK`).'
        % (n8, n9, len(g['hv10r'])),
        [('hv8', 'pa', g['hv8']), ('hv9', 'pa', g['hv9']), ('hv10r', 'new', g['hv10r'])])
    out[os.path.join(U, 'TwinRouteCertsHV.lean')] = text; pins.append(('TwinRouteCertsHV', oks))
    for n in (8, 9):
        text, oks = emit_file('new pairs, N = %d' % n,
                              'Every H-rejected one-Y term with %d leaves at every good state at which it is not in P*A (%d pairs;\n-- completeness by Python enumeration + Lean #eval census of P*A, per-pair facts by the kernel).'
                              % (n, len(g['new%d' % n])), [('new%d' % n, 'new', g['new%d' % n])])
        out[os.path.join(U, 'TwinRouteCertsNew%d.lean' % n)] = text; pins.append(('TwinRouteCertsNew%d' % n, oks))
    for suf, sts in SPLIT10:
        cs = [c for c in g['new10'] if c[0] in sts]
        text, oks = emit_file('new pairs, N = 10, states %s' % ', '.join(map(str, sts)),
                              'Every H-rejected one-Y term with 10 leaves at the states %s at which it is not in P*A (%d pairs;\n-- completeness by Python enumeration + Lean #eval census of P*A, per-pair facts by the kernel).'
                              % (', '.join(map(str, sts)), len(cs)), [('new10', 'new', cs)], sts)
        out[os.path.join(U, 'TwinRouteCertsNew10%s.lean' % suf)] = text; pins.append(('TwinRouteCertsNew10' + suf, oks))
    pin = ['-- generated by probes/stage517_routecert.py emit; do not edit by hand',
           '--! # Stage 517: axiom pins for every decide-checked certificate bundle (TwinRouteCerts*.lean)']
    pin += ['import CombinatorCalculusPlayground.Universality.%s' % m for m, _ in pins]
    for m, oks in pins:
        pin.append('')
        pin.append('-- %s' % m)
        for o in oks:
            pin.append("/-- info: 'TwinRouteCerts.%s' depends on axioms: [propext] -/" % o)
            pin.append('#guard_msgs in #print axioms TwinRouteCerts.%s' % o)
    out[os.path.join(U, 'TwinRouteCertsPins.lean')] = '\n'.join(pin) + '\n'
    return out


def main(argv):
    if len(argv) == 3 and argv[1] == 'pastar-script':
        pastar_script(argv[2]); return 0
    if len(argv) == 3 and argv[1] == 'pastar-parse':
        open(PASTAR, 'w').write(pastar_parse(open(argv[2]).read())); return 0
    if len(argv) != 2 or argv[1] not in ('emit', 'check'): print(USAGE); return 2
    g = select()
    cnt = collections.Counter()
    for name, certs in g.items():
        for sg, t, steps, beta in certs:
            cnt[(name, check(t, sg, steps, beta))] += 1
    for k in sorted(cnt): print(k, cnt[k])
    if any(k[1] != 'ok' for k in cnt): return 1
    if argv[1] == 'emit':
        for path, text in files(g).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
