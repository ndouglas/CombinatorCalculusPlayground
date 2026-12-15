# Stage 523: R64's D-level MH head-hole certificates and the reviewer's C-level certified-map certificates pinned in the
# kernel, a Python checker, and the emitter of the decide-checked Lean data
# `CombinatorCalculusPlayground/Universality/TwinMHCerts*.lean` (checked there by `TwinMH.mhOK` / `mhNeg`,
# `TwinElim.bundleOK` / `bundleNeg` / `pairedOK`, `TwinMH.thOK` / `thNeg`, all `decide +kernel`; soundness
# `TwinMH.MHCert.separates` / `mhOK_separates` / `separates_swap`, `TwinElim.HCert.separates`).
#
# Data: the committed fixtures probes/stage523_mhcerts_fixture.json and probes/stage523_theta_fixture.json
# (provenance inside; built by probes/stage523_build_fixtures.py from the untracked Stage 522 research data — that
# builder is not used here or by the test) and probes/stage521_headhole_fixture.json (R62's 184 derived placements: applied hole j,
# base C or its R0 normal form). Populations:
#   side0 / side1 — R63's 292 open head-hole instances (R64 §1.3 / §1.5), side 0 resp. side 1 of the twin pair at
#                   the applied hole: 147 + 147 distinct (σ_i, D) statements on 50 + 50 distinct D's;
#   widened       — R64 §1.5's 14,652 searched instances: 7,326 distinct (σ_i, D) statements on 814 D's;
#   cmap          — the 1,704 C-level certificates (TwinElim.HCert, certOKH (mp a b) i C) of R64 review m1 at the
#                   certified maps outside {23,24,25}^2 (that those maps are certified is R62's Python verdict).
# Each MH entry is checked here (own replay of the base and of the certificate on D = C[y_i := y, y_j := τ_d], the
# one-Y reading, the final y, extraction on sample ClsFH0(σ_i) fillers; c_j only applied in the base) and in the
# kernel (MHCert.ok). Both hole labellings of an entry are recorded (members). The second labelling is covered in the
# kernel by `TwinMH.separates_swap` / `ThCert.separates_swap` for every passing entry; that it is the R62 placement
# swap01 C (head hole flipped) is checked here in Python only (`orient_rows`, review m1: no orientation rows pinned).
# Negative controls, for every MH entry: neg_w (τ_d := S; the route runs through the inserted side, so the replay
# fails), neg_drop (last token dropped; the final y is not reached); cmap: neg_fin (wrong final constant); for every
# Θ entry: neg_flip (head hole i := 1 - i; the applied-hole check `appliedGE` fails) and neg_x0 (x̂ := c₀; the
# `!occursC 0 x̂` check fails), and on every 10th Θ entry the final-constant control neg_drop (review m2).
# CLI:  python3 probes/stage523_mhcerts.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage523_mhcerts.py check    (re-checks only; exit 1 on a failure)
import collections, json, os, sys

import stage517_routecert as R5
import stage521_headhole as H

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
FIXTURE = os.path.join(HERE, 'stage523_mhcerts_fixture.json')
CHUNK = 100
PER_FILE = 1000
POPS = ('side0', 'side1', 'widened')
USAGE = 'usage: stage523_mhcerts.py emit|check'


# ---------------- fixture ----------------
def dec(n):
    """the redex path of a binary numeral (TwinMH.decPath)."""
    out = []
    while n > 1:
        out.append(n % 2); n //= 2
    return out[::-1]


def toks(s):
    return [H._tok(k) for k in s.split(',')] if s else []


def load():
    F = json.load(open(FIXTURE))
    P, _ = H.load_fixture()
    rows = H.elim_rows(P)
    place = {(r['ts'], 'y%d' % r['j']): dict(r, bps=row['ps']) for r, row in zip(P, rows)}
    return F, place


def Dof(t, i, w):
    if t == 'S': return 'S'
    if t in ('y0', 'y1'): return 'y' if t == i else w
    return (Dof(t[0], i, w), Dof(t[1], i, w))


def swap01(t):
    if t == 'y0': return 'y1'
    if t == 'y1': return 'y0'
    if isinstance(t, str): return t
    return (swap01(t[0]), swap01(t[1]))


def entry(e, F, place):
    """the MH entry as data: C, i, bps, base B, τ_d, σ, steps, β."""
    pl = place[(e['t'], e['j'])]
    tau = F['pairs'][e['pair']][e['side']]
    B = R5.replay(pl['t'], pl['bps'])
    return dict(C=pl['t'], ts=pl['ts'], i=pl['i'], bps=pl['bps'], B=B, tau=tau, si=e['si'],
                steps=[dec(n) for n in e['ps']], beta=toks(e['beta']), members=e['members'], src=pl['src'])


def check_mh(x, w=None, beta=None, taus=None):
    """'ok' or the first failure (TwinMH.MHCert.ok, plus the filling comparison)."""
    if x['B'] is None: return 'bad_base'
    if H.min_args(x['B'], 'y%d' % (1 - x['i'])) < 1: return 'not_applied'
    D = Dof(x['B'], 'y%d' % x['i'], R5.parse(x['tau']) if w is None else w)
    return R5.check(D, x['si'], x['steps'], x['beta'] if beta is None else beta, taus)


def orient_rows(x, place):
    """members other than the representative: each must be the hole exchange of the representative context."""
    out = []
    for t, j in x['members']:
        if t == x['ts']: continue
        pl = place[(t, j)]
        assert pl['t'] == swap01(x['C']) and pl['i'] == 1 - x['i'], (t, j)
        out.append(t)
    return out


def check_cmap(c, taus=None):
    t = R5.parse(c['t'])
    D = R5.replay(t, [dec(n) for n in c['ps']])
    if D is None: return 'bad_steps'
    m = tuple(c['map'])
    E = R5.extract(toks(c['beta']), D, H.st_map(m), H.headOk_map(m), True)
    if E is None: return 'extract_fail'
    if R5.leaf(E) != 'y%d' % c['fin']: return 'wrong_final'
    for tp in (H.filler_pairs(m, 2) if taus is None else taus):
        if R5.extract(toks(c['beta']), H.fill2(tp, D), R5.st_pure, R5.headOk_pure, False) != H.fill2(tp, E):
            return 'fill_mismatch'
    return 'ok'


# ---------------- the Θ(X, S) family (R64 §1.4) ----------------
THETA_FIXTURE = os.path.join(HERE, 'stage523_theta_fixture.json')
THETA_NEG_STEP = 10


def load_theta():
    return json.load(open(THETA_FIXTURE))


def th1(X):
    """Θ₁(X, S) = S (S (S S) S) (S X S)."""
    return (('S', (('S', ('S', 'S')), 'S')), (('S', X), 'S'))


def Dof2(t, i, w):
    """TwinMH.Dof with the head hole kept as c₀ = y0 (two-constant reading)."""
    if t == 'S': return 'S'
    if t in ('y0', 'y1'): return 'y0' if t == i else w
    return (Dof2(t[0], i, w), Dof2(t[1], i, w))


def entry_th(e, place):
    pl = place[(e['t'], e['j'])]
    return dict(C=pl['t'], ts=pl['ts'], i=pl['i'], bps=pl['bps'], B=R5.replay(pl['t'], pl['bps']), src=pl['src'],
                xg=R5.parse(e['xg'].replace('x', 'y1')), xs=e['xg'], fn=e['fn'], si=e['si'], s=e['s'],
                steps=[dec(n) for n in e['ps']], beta=toks(e['beta']), members=e['members'])


def check_th(x, beta=None, taus=None):
    """'ok' or the first failure (TwinMH.ThCert.ok, plus the filling comparison at both constants)."""
    if _occurs(x['xg'], 'y0'): return 'xg_has_c0'
    if x['B'] is None: return 'bad_base'
    if H.min_args(x['B'], 'y%d' % (1 - x['i'])) < 1: return 'not_applied'
    D = Dof2(x['B'], 'y%d' % x['i'], th1(x['xg']))
    D2 = R5.replay(D, x['steps'])
    if D2 is None: return 'bad_steps'
    m = (x['si'], x['s'])
    bt = x['beta'] if beta is None else beta
    E = R5.extract(bt, D2, H.st_map(m), H.headOk_map(m), True)
    if E is None: return 'extract_fail'
    if R5.leaf(E) != 'y0': return 'wrong_final'
    for tp in (H.filler_pairs(m, 2) if taus is None else taus):
        if R5.extract(bt, H.fill2(tp, D2), R5.st_pure, R5.headOk_pure, False) != H.fill2(tp, E):
            return 'fill_mismatch'
    return 'ok'


def _occurs(t, c):
    return t == c if isinstance(t, str) else (_occurs(t[0], c) or _occurs(t[1], c))


def theta_orient(T, place):
    """one orientation row per distinct representative context (the other labelling of each member)."""
    rows = {}
    for x in T:
        for t, j in x['members']:
            if t == x['ts']: continue
            pl = place[(t, j)]
            assert pl['t'] == swap01(x['C']) and pl['i'] == 1 - x['i'], (t, j)
            rows[x['ts']] = '(%s, %s)' % (lean_tm(x['C']), lean_tm(pl['t']))
    return [rows[k] for k in sorted(rows)]


def lean_th(x, beta=None, i=None, xg=None):
    return '⟨%s, %d, %s, %s, %d, %d, %s, %s⟩' % (
        lean_tm(x['C']), x['i'] if i is None else i, lean_nats([enc(p) for p in x['bps']]), lean_tm(x['xg'] if xg is None else xg), x['si'], x['s'],
        lean_nats([enc(p) for p in x['steps']]), H.lean_toks(x['beta'] if beta is None else beta))


# ---------------- Lean emission ----------------
lean_tm = H.lean_tm


def lean_term(t):
    """a closed pure-S `Term` literal."""
    if t == 'S': return 'S'
    return 'app %s %s' % (_pt(t[0]), _pt(t[1]))


def _pt(t):
    return lean_term(t) if isinstance(t, str) else '(' + lean_term(t) + ')'


def lean_nats(L):
    return '[' + ', '.join(str(n) for n in L) + ']'


def enc(p):
    n = 1
    for b in p: n = 2 * n + b
    return n


def lean_mh(x, wname, beta=None, wlit=None):
    return '⟨%s, %d, %s, %s, %d, %s, %s⟩' % (
        lean_tm(x['C']), x['i'], lean_nats([enc(p) for p in x['bps']]), wlit or wname, x['si'],
        lean_nats([enc(p) for p in x['steps']]), H.lean_toks(x['beta'] if beta is None else beta))


def lean_hcert(c):
    return '⟨%d, %d, %d, %s, %s, %s⟩' % (c['map'][0], c['map'][1], c['fin'], lean_tm(R5.parse(c['t'])),
                                         H.lean_paths([dec(n) for n in c['ps']]), H.lean_toks(toks(c['beta'])))


def chunks(L, n=CHUNK):
    return [L[i:i + n] for i in range(0, len(L), n)]


def header(title, note, imports, extra=''):
    return ('-- generated by probes/stage523_mhcerts.py emit; do not edit by hand\n'
            '--! # Stage 523: %s\n-- %s\n%s\n\nset_option Elab.async false\n\nnamespace TwinMHCerts\n\n'
            'open Term\nopen C45 (GT)\nopen TwinMH (MHCert mhOK mhNeg orientOK)\nopen TwinElim (HCert bundleOK bundleNeg)\n'
            'open TwinElim.Lit\n%s' % (title, note, '\n'.join('import ' + m for m in imports), extra))


MOD = 'CombinatorCalculusPlayground.Universality.'


def wnames(F):
    """the inserted twin sides used: name per (pair, side)."""
    used = sorted({(e['pair'], e['side']) for p in POPS for e in F[p]})
    return {k: 'w%d_%d' % k for k in used}


def emit_w(F):
    W = wnames(F)
    out = [header('the inserted twin sides of the MH certificates (closed `GT` terms and their `Term`s)',
                  'each `w` is the embedding of its `τ` (`emb_…`, by `rfl`); pair index / side as in the fixture.',
                  [MOD + 'TwinMH'])]
    for (p, s), nm in sorted(W.items()):
        t = R5.parse(F['pairs'][p][s])
        out.append('/-- side %d of pair %d: `%s`. -/' % (s, p, F['pairs'][p][s]))
        out.append('def %s : GT Nat := %s\n' % (nm, lean_tm(t)))
        out.append('def τ%d_%d : Term := %s\n' % (p, s, lean_term(t)))
        out.append('theorem emb_%s : TwinKappa.emb τ%d_%d = some %s := rfl\n' % (nm, p, s, nm))
    out.append('end TwinMHCerts\n')
    return '\n'.join(out)


def mh_file(title, note, parts, imports, extra=''):
    """parts: list of (name, kind, entries as Lean strings)."""
    out = [header(title, note, imports, extra)]
    oks = []
    for nm, kind, ents in parts:
        if kind == 'orient':
            out.append('/-- orientation rows, %s (%d): the second hole labelling is the hole exchange. -/' % (nm, len(ents)))
            out.append('def %s : List (GT Nat × GT Nat) := [\n  %s]\n' % (nm, ',\n  '.join(ents)))
            out.append('theorem %s_ok : %s.all (fun p => orientOK p.1 p.2) = true := by decide +kernel\n' % (nm, nm))
        elif kind in ('th', 'thneg'):
            chk = 'thOK' if kind == 'th' else 'thNeg'
            out.append('/-- %s (%d). -/' % (nm, len(ents)))
            out.append('def %s : List ThCert := [\n  %s]\n' % (nm, ',\n  '.join(ents)))
            out.append('theorem %s_ok : %s %s = true := by decide +kernel\n' % (nm, chk, nm))
        elif kind in ('mh', 'mhneg'):
            ty, chk = ('MHCert', 'mhOK') if kind == 'mh' else ('MHCert', 'mhNeg')
            out.append('/-- %s (%d). -/' % (nm, len(ents)))
            out.append('def %s : List %s := [\n  %s]\n' % (nm, ty, ',\n  '.join(ents)))
            out.append('theorem %s_ok : %s %s = true := by decide +kernel\n' % (nm, chk, nm))
        else:
            chk = 'bundleOK' if kind == 'hc' else 'bundleNeg'
            out.append('/-- %s (%d). -/' % (nm, len(ents)))
            out.append('def %s : List HCert := [\n  %s]\n' % (nm, ',\n  '.join(ents)))
            out.append('theorem %s_ok : %s %s = true := by decide +kernel\n' % (nm, chk, nm))
            if kind == 'hc':
                out.append('theorem %s_paired : TwinElim.pairedOK %s TwinHeadHoleCerts.allRows = true := by decide +kernel\n'
                           % (nm, nm))
                oks.append(nm + '_paired')
        oks.append(nm + '_ok')
    return out, oks


def build(F, place, TH=None):
    """the generated files; each imports the previous one, so `lake build` checks them one at a time (memory)."""
    W = wnames(F)
    TH = TH or load_theta()
    prev = [MOD + 'TwinMHCertsW']
    X = {p: [entry(e, F, place) for e in F[p]] for p in POPS}
    files, pins = {}, []
    # (a) the 292: both sides, negatives
    parts = []
    for p in ('side0', 'side1'):
        for n, ch in enumerate(chunks(X[p])):
            parts.append(('%s_%d' % (p, n), 'mh', [lean_mh(x, W[(e['pair'], e['side'])]) for x, e in
                                                   zip(ch, F[p][n * CHUNK:(n + 1) * CHUNK])]))
        for n, ch in enumerate(chunks(X[p])):
            parts.append(('%s_neg_w_%d' % (p, n), 'mhneg', [lean_mh(x, None, wlit='s') for x in ch]))
            parts.append(('%s_neg_drop_%d' % (p, n), 'mhneg', [lean_mh(x, W[(e['pair'], e['side'])], beta=x['beta'][:-1])
                                                             for x, e in zip(ch, F[p][n * CHUNK:(n + 1) * CHUNK])]))
    body, oks = mh_file('R63\'s 292 open head-hole instances: 147 + 147 distinct (σ_i, D) D-level certificates (R64 §1.3, §1.5)',
                        'kernel per certificate (`mhOK`); placements / coverage a Python verdict (fixture provenance).',
                        parts, prev)
    prev = [MOD + 'TwinMHCerts292']
    body.append(NONVAC)
    oks += ['side0_entry0', 'side0_sep0']
    files['TwinMHCerts292'] = '\n'.join(body + ['end TwinMHCerts\n'])
    pins.append(('TwinMHCerts292', oks))
    # (b) widened
    wide = list(zip(X['widened'], F['widened']))
    for f, part in enumerate(chunks(wide, PER_FILE)):
        parts = []
        base = f * PER_FILE // CHUNK
        for n, ch in enumerate(chunks(part)):
            parts.append(('wide_%d' % (base + n), 'mh', [lean_mh(x, W[(e['pair'], e['side'])]) for x, e in ch]))
        body, oks = mh_file('R64\'s widened MH population, distinct (σ_i, D) certificates, file %d' % f,
                            'R64 §1.5 (14,652 searched instances; 7,326 distinct up to relabelling, 814 D\'s); '
                            'kernel per certificate (`mhOK`).', parts, prev)
        nm = 'TwinMHCertsWide%d' % f
        files[nm] = '\n'.join(body + ['end TwinMHCerts\n'])
        pins.append((nm, oks))
        prev = [MOD + nm]
    # widened negatives: neg_drop and neg_w on every entry
    for f, part in enumerate(chunks(wide, PER_FILE)):
        parts = []
        base = f * PER_FILE // CHUNK
        for n, ch in enumerate(chunks(part)):
            parts.append(('wide_neg_drop_%d' % (base + n), 'mhneg',
                          [lean_mh(x, W[(e['pair'], e['side'])], beta=x['beta'][:-1]) for x, e in ch]))
            parts.append(('wide_neg_w_%d' % (base + n), 'mhneg', [lean_mh(x, None, wlit='s') for x, e in ch]))
        body, oks = mh_file('negative controls for the widened MH certificates, file %d' % f,
                            'neg_drop: last token dropped (final y not reached); neg_w: τ_d := S (the route runs '
                            'through the inserted side; replay fails). `mhNeg`: every entry fails `MHCert.ok`.',
                            parts, prev)
        nm = 'TwinMHCertsWideNeg%d' % f
        files[nm] = '\n'.join(body + ['end TwinMHCerts\n'])
        pins.append((nm, oks))
        prev = [MOD + nm]
    # (c) cmap
    parts = []
    for n, ch in enumerate(chunks(F['cmap'])):
        parts.append(('cmap_%d' % n, 'hc', [lean_hcert(c) for c in ch]))
    for n, ch in enumerate(chunks(F['cmap'])):
        parts.append(('cmap_neg_fin_%d' % n, 'hcneg', [lean_hcert(dict(c, fin=1 - c['fin'])) for c in ch]))
    body, oks = mh_file('the 1,704 C-level certificates at the certified maps outside {23, 24, 25}² (R64 review m1)',
                        'certOKH (mp a b) i C ending in the head hole (`bundleOK`), paired with Stage 521\'s Lemma E rows; '
                        'that these maps are certified is R62\'s Python verdict.',
                        parts, prev + [MOD + 'TwinHeadHoleCerts'])
    files['TwinMHCertsCmap'] = '\n'.join(body + ['end TwinMHCerts\n'])
    pins.append(('TwinMHCertsCmap', oks))
    files['TwinMHCertsW'] = emit_w(F)
    pins.insert(0, ('TwinMHCertsW', ['emb_' + nm for _, nm in sorted(W.items())]))
    prev = [MOD + 'TwinMHCertsCmap', MOD + 'TwinMHTheta']
    T = [entry_th(e, place) for e in TH['certs']]
    ex = 'open TwinMH (ThCert thOK thNeg)\n'
    for f, part in enumerate(chunks(T, PER_FILE)):
        parts = []
        base = f * PER_FILE // CHUNK
        for n, ch in enumerate(chunks(part)):
            parts.append(('theta_%d' % (base + n), 'th', [lean_th(x) for x in ch]))
        body, oks = mh_file('Θ(X, S) family certificates at σ_i ∈ {23, 24, 25}, file %d' % f,
                            'R64 §1.4: two-constant certificates on D(x) = C[y_i := c₀, y_j := Θ₁(x̂, S)] (`ThCert.ok`, '
                            'kernel per certificate); rows / coverage a Python verdict (fixture provenance).',
                            parts, prev, ex)
        if f == 0:
            body.append(THETA_NONVAC)
            oks += ['theta_entry0', 'theta_sep0', 'theta_sep0_inst']
        nm = 'TwinMHThetaCerts%d' % f
        files[nm] = '\n'.join(body + ['end TwinMHCerts\n'])
        pins.append((nm, oks))
        prev = [MOD + nm]
    for f, part in enumerate(chunks(T, PER_FILE)):
        base = f * PER_FILE // CHUNK
        parts = []
        for n, ch in enumerate(chunks(part)):
            parts.append(('theta_neg_flip_%d' % (base + n), 'thneg', [lean_th(x, i=1 - x['i']) for x in ch]))
            parts.append(('theta_neg_x0_%d' % (base + n), 'thneg', [lean_th(x, xg='y0') for x in ch]))
            parts.append(('theta_neg_drop_%d' % (base + n), 'thneg',
                          [lean_th(x, beta=x['beta'][:-1]) for x in ch[::THETA_NEG_STEP]]))
        body, oks = mh_file('negative controls for the Θ-family certificates, file %d' % f,
                            'neg_flip: head hole i := 1 - i (`appliedGE` fails); neg_x0: x̂ := c₀ (`!occursC 0 x̂` '
                            'fails); neg_drop (every %d-th entry): last token dropped, a final-constant control. '
                            '`thNeg`: every entry fails `ThCert.ok`.' % THETA_NEG_STEP, parts, prev, ex)
        nm = 'TwinMHThetaNeg%d' % f
        files[nm] = '\n'.join(body + ['end TwinMHCerts\n'])
        pins.append((nm, oks))
        prev = [MOD + nm]
    pin = ['-- generated by probes/stage523_mhcerts.py emit; do not edit by hand',
           '--! # Stage 523: axiom pins for the decide-checked MH bundles (TwinMHCerts*.lean)']
    pin += [prev[0].join(['import ', ''])]
    pin.append('')
    for _, oks in pins:
        for o in oks:
            ax = PIN_AX.get(o, '' if o.endswith('_paired') else '[propext]')
            msg = 'does not depend on any axioms' if ax == '' else 'depends on axioms: %s' % ax
            pin.append("/-- info: 'TwinMHCerts.%s' %s -/" % (o, msg))
            pin.append('#guard_msgs in #print axioms TwinMHCerts.%s' % o)
    files['TwinMHCertsPins'] = '\n'.join(pin) + '\n'
    return {os.path.join(U, nm + '.lean'): txt for nm, txt in files.items()}, X


PIN_AX = {'side0_sep0': '[propext, Quot.sound]', 'theta_sep0': '[propext, Quot.sound]',
          'theta_sep0_inst': '[propext, Quot.sound]'}

NONVAC = '''/-- the first side-0 entry: `S S S (S (S y₁)) (y₀ S)`, head hole y₁ at σ_i = 24, fixture pair 0
(t2wide pair 2) = Θ(S (S S), S), side 0. -/
theorem side0_entry0 : side0_0[0]? = some ⟨a (a (a (a s s) s) (a s (a s y1))) (a y0 s), 1, [], w0_0, 24,
    [2, 1, 1, 1, 3, 3, 3, 60, 120, 120, 60, 60, 30, 60, 60, 30, 492, 492, 492, 246, 246, 246, 123],
    [.na, .na, .na, .nf, .na, .na, .na, .na, .s1]⟩ := rfl

/-- **non-vacuity of the pinned 292** [kernel]: at the first entry, any Θ(S (S S), S) sides at the applied hole y₀
(their twin law is `TwinSchemas.Θ_app_joinable`) and P1's sides at the head hole y₁ (state 24): not joinable. -/
theorem side0_sep0 : ¬ Joinable
    (TwinRouteH.fillH (TwinMH.hmap 1 twin₁ (TwinSchemas.Θ₁ (app S (app S S)) S))
      (a (a (a (a s s) s) (a s (a s y1))) (a y0 s)))
    (TwinRouteH.fillH (TwinMH.hmap 1 twin₂ (TwinSchemas.Θ₂ (app S (app S S)) S))
      (a (a (a (a s s) s) (a s (a s y1))) (a y0 s))) :=
  TwinMH.mhOK_separates side0_0_ok (List.mem_of_getElem? side0_entry0) emb_w0_0 (TwinMH.TwinLaw.refl 1 _)
    (TwinElim.TwinLaw.one fun v => (TwinSchemas.Θ_app_joinable _ _ v).symm) TwinElim.Ex.cls_twin₁
    TwinElim.Ex.cls_twin₂ C43P.tp_P1.n₁ C43P.tp_P1.n₂ TwinElim.Ex.P1_rhSuf
'''


def run_checks(F, place):
    X = {p: [entry(e, F, place) for e in F[p]] for p in POPS}
    res = {}
    for p in POPS:
        res[p] = collections.Counter(check_mh(x) for x in X[p])
        res[p + '_neg_w'] = collections.Counter(check_mh(x, w='S', taus=[]) for x in X[p])
        res[p + '_neg_drop'] = collections.Counter(check_mh(x, beta=x['beta'][:-1], taus=[]) for x in X[p])
        for x in X[p]: orient_rows(x, place)
    res['cmap'] = collections.Counter(check_cmap(c) for c in F['cmap'])
    res['cmap_neg_fin'] = collections.Counter(check_cmap(dict(c, fin=1 - c['fin']), taus=[]) for c in F['cmap'])
    T = [entry_th(e, place) for e in load_theta()['certs']]
    res['theta'] = collections.Counter(check_th(x) for x in T)
    res['theta_neg_flip'] = collections.Counter(check_th(dict(x, i=1 - x['i']), taus=[]) for x in T)
    res['theta_neg_x0'] = collections.Counter(check_th(dict(x, xg='y0'), taus=[]) for x in T)
    res['theta_neg_drop'] = collections.Counter(check_th(x, beta=x['beta'][:-1], taus=[]) for x in T[::THETA_NEG_STEP])
    theta_orient(T, place)
    return res


THETA_NONVAC = '''/-- the first Θ-family entry: X symbolic (x̂ = c₁), the first placement `S S S (S y₀) (y₁ S)`, σ_i = 23. -/
theorem theta_entry0 : ∃ e, theta_0[0]? = some e ∧ e.xg = .c 1 ∧ e.σ = 23 ∧ e.i = 0 := ⟨_, rfl, rfl, rfl, rfl⟩

/-- **non-vacuity of the Θ-family bundle** [kernel]: at the first entry, for every normal K-free X of the entry's
state, κ's sides at the head hole y₀ (state 23) and the Θ₁ / Θ₂(X, S) sides at the applied hole: not joinable. -/
theorem theta_sep0 : ∀ e, theta_0[0]? = some e → e.σ = 23 → ∀ {X : Term}, KFree X → NormalForm X →
    HnfAut.st X = e.s → ∀ b b' : Bool, ¬ Joinable
      (TwinRouteH.fillH (TwinMH.hmap e.i TwinKappa.κ₁ (if b then TwinSchemas.Θ₁ (TwinMH.Xof e.xg X) S
        else TwinSchemas.Θ₂ (TwinMH.Xof e.xg X) S)) e.C)
      (TwinRouteH.fillH (TwinMH.hmap e.i TwinKappa.κ₂ (if b' then TwinSchemas.Θ₁ (TwinMH.Xof e.xg X) S
        else TwinSchemas.Θ₂ (TwinMH.Xof e.xg X) S)) e.C) := by
  intro e he hσ X hk hn hs b b'
  have hok := List.all_eq_true.mp theta_0_ok e (List.mem_of_getElem? he)
  exact TwinMH.ThCert.separates_Θ hok hk hn hs (hσ ▸ TwinElim.Ex.cls_κ₁) (hσ ▸ TwinElim.Ex.cls_κ₂) TwinOmega.kappa_normal.1
    TwinOmega.kappa_normal.2 (TwinFinalHit.rhSuf_of_rh_eq (by decide) rfl) b b'

/-- **a concrete Θ instance** [kernel] (review m3): `theta_sep0` at X = `S (S (S S))` (normal, K-free, state 3 = the
first entry's c₁-state), on `S S S (S y₀) (y₁ S)`: κ₁ / κ₂ at the head hole y₀, Θ₁ / Θ₂(`S (S (S S))`, S) at the
applied hole y₁ — not joinable. -/
theorem theta_sep0_inst : ¬ Joinable
    (TwinRouteH.fillH (TwinMH.hmap 0 TwinKappa.κ₁ (TwinSchemas.Θ₁ (app S (app S (app S S))) S))
      (a (a (a (a s s) s) (a s y0)) (a y1 s)))
    (TwinRouteH.fillH (TwinMH.hmap 0 TwinKappa.κ₂ (TwinSchemas.Θ₂ (app S (app S (app S S))) S))
      (a (a (a (a s s) s) (a s y0)) (a y1 s))) :=
  theta_sep0 _ (by rfl) rfl (X := app S (app S (app S S))) ((kFree_iff).1 rfl) (stepOnce_none_normal rfl)
    (by decide) true false
'''


def passed(res):
    for k, c in res.items():
        if ('neg' in k) == ('ok' in c) or ('neg' not in k and set(c) != {'ok'}): return False
    return True


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check'): print(USAGE); return 2
    F, place = load()
    res = run_checks(F, place)
    for k, c in res.items(): print(k, dict(c))
    if not passed(res): return 1
    if argv[1] == 'emit':
        out, _ = build(F, place)
        for path, text in out.items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
