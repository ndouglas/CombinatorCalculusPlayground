# Stage 532: Proposition PP (R69 §4.2–§4.3) pinned in the kernel — a Python checker and the emitter of the
# decide-checked Lean files `CombinatorCalculusPlayground/Universality/TwinPPCerts*.lean` (one `decide +kernel` per
# check, combined by `TwinPP.not_joinable_of_checks`: the twin fillings of the member are not joinable).
#
# A PP certificate is a Stage 528 tree automaton (leaf S -> 0, leaf y -> 1, transitions (q1, q2, q)) with
#   (M) the member (hole read as y) has a run into the root;
#   (C) Stage 528's closure (`TwinInv.closedOKG`);
#   (Y) the y-rule for both twin sides (`TwinObstr.yRuleOK`);
#   (PP) the least pair table R (seeds (0, 0), (1, p) for p in runs(tau1), (p, 1) for p in runs(tau2); closed under
#        componentwise application) does not contain (root, root) (`TwinPP.pairOKF` with the emitted table, chunked
#        as `TwinPP.at2` lookups tied to the transitions by `TwinPP.coverOK`; the controls use `TwinPP.pairOK`, the
#        kernel's own least table);
# and the fillers pass `TwinPP.sidesOK` (K-free, normal, distinct, neither a proper subterm of the other).
# Data: the committed fixture probes/stage532_ppcert_fixture.json — the 5 Stage 530 automata (Stage 529 reviewer) and
# the 35 Stage 531 automata `probes/prototypes/stage531/aut/blkK*.json` (R69 §4.4) for the other (member, pair)
# instances; controls: two H-accepted automata (`y S`, `S S y S`, P3), the Stage 530 `noy` mutation and the positive
# control t1 / P3 (separated, PP passes).
# CLI:  python3 probes/stage532_ppcert.py emit       (re-checks, then writes the Lean files)
#       python3 probes/stage532_ppcert.py check      (re-checks only; exit 1 on a failure)
#       python3 probes/stage532_ppcert.py fixture    (rebuilds the fixture from the untracked Stage 531 data, directory
#                                                    $S531_AUT or probes/prototypes/stage531/aut, and the Stage 530 fixture)
import json, os, sys

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage530_obstrcert as O

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage532_ppcert_fixture.json')
USAGE = 'usage: stage532_ppcert.py emit|check|fixture'
PAIR_TWINS = {p: (v[0], v[1], v[2]) for p, v in D.LEAN_PAIR.items()}
P1 = '(S (S (S S)) (S (S S)) (S S))'
# R68 §1.3's blocked table, row order (bN = row N; b1, b5, b6 as in Stage 530)
MEMBERS = [('b1', 'S S S (S (S y)) ' + P1), ('b2', 'S (S S S (S (S y)) %s)' % P1), ('b3', 'S S S (S (S y)) %s S' % P1),
           ('b4', 'S S S (S (S (S y))) ' + P1), ('b5', 'S (S (S S)) (S (S y)) ' + P1),
           ('b6', 'S S (S S) (S (S y)) ' + P1), ('b7', 'S S S S (S (S y)) ' + P1),
           ('b8', 'S (S S) (S (S y)) %s S' % P1), ('b9', 'S (S (S (S (S S S (S (S y)))))) (S (S S)) (S S)'),
           ('b10', 'S (S (S (S (S (S S) (S (S y)))))) (S (S S)) (S S)')]
PAIRS = ['P1', 'P2', 'P3', 'P4']
CTL_ACC = ['ctl_yS_P3_K1.json', 'ctl_SSyS_P3_K1.json']
S531 = os.environ.get('S531_AUT', os.path.join(HERE, 'prototypes', 'stage531', 'aut'))


def load_fixture():
    return json.load(open(FIXTURE))


def pairs():
    return O.pairs()


def member_of(term):
    for nm, t in MEMBERS:
        if R5.parse(t) == R5.parse(term): return nm
    return None


# ---------------- the fixture ----------------
def build_fixture():
    f530 = O.load_fixture()
    certs = []
    have = set()
    for c in f530['certs']:
        e = dict(c); e['source'] = 'stage530_obstrcert_fixture.json:' + c['source']
        certs.append(e); have.add((c['name'], c['pair']))
    for fn in sorted(os.listdir(S531)):
        if not fn.startswith('blkK'): continue
        c = json.load(open(os.path.join(S531, fn)))
        nm = member_of(c['term'])
        assert nm is not None, fn
        if (nm, c['pair']) in have: continue
        e = {k: c[k] for k in ('term', 'pair', 'sigma', 'K', 'leaves', 'nstates', 'root', 'trans')}
        e['name'] = nm; e['source'] = 'prototypes/stage531/aut/' + fn
        certs.append(e); have.add((nm, c['pair']))
    order = {nm: i for i, (nm, _) in enumerate(MEMBERS)}
    certs.sort(key=lambda c: (order[c['name']], c['pair']))
    acc = []
    for fn in CTL_ACC:
        c = json.load(open(os.path.join(S531, fn)))
        e = {k: c[k] for k in ('term', 'pair', 'sigma', 'K', 'leaves', 'nstates', 'root', 'trans')}
        e['source'] = 'prototypes/stage531/aut/' + fn
        acc.append(e)
    prov = ('Stage 532 fixture. certs: the 5 Stage 530 automata (copied from probes/stage530_obstrcert_fixture.json, '
            'the Stage 529 reviewer\'s regenerations) and the 35 other (member, pair) automata saved by Stage 531 '
            '(probes/prototypes/stage531/aut/blkK*.json, R69 §4.4, regenerated with R68\'s completion at R68\'s K; '
            'untracked there). acc: hand H-accepted controls (Stage 531 aut/ctl_*.json). noy, pos: the Stage 530 '
            'mutation and positive controls. Leaf S -> 0, leaf y -> 1, transitions [q1, q2, q]. Names: bN = row N of '
            'the R68 §1.3 blocked table.')
    return {'provenance': prov, 'certs': certs, 'acc': acc, 'noy': f530['noy'], 'pos': f530['pos']}


# ---------------- the checks (transcribing TwinPP) ----------------
def normal(t):
    if isinstance(t, str): return True
    if isinstance(t[0], tuple) and isinstance(t[0][0], tuple) and t[0][0][0] == 'S': return False
    return normal(t[0]) and normal(t[1])


def subterms(t):
    out = {t}
    if isinstance(t, tuple): out |= subterms(t[0]) | subterms(t[1])
    return out


def sides_ok(p):
    a, b, _ = pairs()[p]
    a, b = R5.parse(a), R5.parse(b)
    psub = lambda s, t: isinstance(t, tuple) and (s in subterms(t[0]) or s in subterms(t[1]))
    return normal(a) and normal(b) and a != b and not psub(a, b) and not psub(b, a)


def groups(c):
    G = [[] for _ in range(c['nstates'])]
    for q1, q2, q in c['trans']: G[q1].append((q2, q))
    return G


def least_table(c, yy=False):
    """the least pair table (`TwinPP.pairLfp`'s fixpoint) and the number of rounds; rows sorted."""
    out = I.index(c['trans']); G = groups(c)
    t1, t2, _ = pairs()[c['pair']]
    R = {(0, 0)} | {(1, p) for p in I.run_states(out, R5.parse(t1))} | {(p, 1) for p in I.run_states(out, R5.parse(t2))}
    if yy: R.add((1, 1))
    rounds = 0
    while True:
        new = set(R)
        for a, a2 in R:
            for b, q in G[a]:
                for b2, q2 in G[a2]:
                    if (b, b2) in R: new.add((q, q2))
        rounds += 1
        if new == R: break
        R = new
    rows = [[] for _ in range(max(c['nstates'], 1 + max(a for a, _ in R)))]
    for a, b in sorted(R): rows[a].append(b)
    while rows and not rows[-1]: rows.pop()
    return R, rows, rounds


def pure_root_term(c):
    """a pure S-term with a run into the root (witnesses of the least pure-state set, smallest first; None if the
    root is not a pure state)."""
    W = {0: 'S'}
    changed = True
    while changed:
        changed = False
        for q1, q2, q in sorted(c['trans'], key=lambda e: (R5.size(W[e[0]]) + R5.size(W[e[1]])
                                                          if e[0] in W and e[1] in W else 10 ** 9)):
            if q1 in W and q2 in W and q not in W:
                W[q] = (W[q1], W[q2]); changed = True
                break
    return W.get(c['root'])


def check(c):
    t = R5.parse(c['term'])
    t1, t2, _ = pairs()[c['pair']]
    out = I.index(c['trans'])
    r = {'mem': c['root'] in I.run_states(out, t)}
    r['matches'], fails = I.closure(c['trans'])
    r['closure_failures'] = len(fails)
    r['y_matches'], r['y_failures'] = O.yrule(c['trans'], [R5.parse(t1), R5.parse(t2)])
    R, rows, rounds = least_table(c)
    r['R_size'] = len(R); r['rounds'] = rounds
    r['rootroot'] = (c['root'], c['root']) in R
    r['rootroot_yy'] = (c['root'], c['root']) in least_table(c, yy=True)[0]
    r['sides'] = sides_ok(c['pair'])
    r['ok'] = r['mem'] and not fails and r['y_failures'] == 0 and not r['rootroot'] and r['sides']
    return r


# ---------------- Lean emission ----------------
U = D.U


def gt_lit(t):
    S = D.Store()
    return S.to_lean(S.of_tuple(t), {})


def lean_chunks(xs, f, k=32):
    """a list in chunks of k (the `TwinPP.at2` layout), one chunk per line."""
    return '[\n  ' + ',\n  '.join('[' + ', '.join(f(x) for x in xs[i:i + k]) + ']' for i in range(0, len(xs), k)) + ']'


def lean_rows(rows):
    return '[' + ', '.join('[' + ', '.join(map(str, r)) + ']' for r in rows) + ']'


HEAD_BASE = '''-- generated by probes/stage532_ppcert.py emit; do not edit by hand
--! # Stage 532: Proposition PP on the blocked class — the twin pairs, the members, the controls
-- `TwinPP` instances (R69 §4.4): the four kernel twin pairs pass `TwinPP.sidesOK` (K-free, normal, distinct, neither a
-- proper subterm of the other) and are the `C43P.TwinPair` sides; the ten blocked members of R68 §1.3 (`bN` = row N)
-- as one-`Y` terms and contexts (`ctx_*`). The per-member separations are in `TwinPPCertsB*.lean`.
-- Controls (all [kernel]): the H-accepted contexts `y S` and `S S y S` fail PP — `pairOK` is false at the given fuel
-- (`acc_*_fails`; that the least table contains `(root, root)` is checked in Python) and a pure term is in `L(root)`, so no table passes (`acc_*_noPP`, review m1);
-- the Stage 530 `noy` mutation fails (Y); the least table with the forbidden `(y, y)` seed contains `(root, root)`
-- (`yy_*`); the positive control t₁ / P3 (separated) passes PP as well (`pos_sep`).
-- Data: fixture `probes/stage532_ppcert_fixture.json`.
import CombinatorCalculusPlayground.Universality.TwinPP

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000

namespace TwinPPCerts

open C45 (GT Tm)
open TwinPP (pairOK pairOKR pairOKF at2 coverOK ofT sidesOK not_joinable_of_checks)
open TwinObstr (toY yRuleOK)
open TwinElim.Lit
'''


def member_head(nm):
    return '''-- generated by probes/stage532_ppcert.py emit; do not edit by hand
--! # Stage 532: `%s` is separated for P1–P4 by Proposition PP [kernel]
-- PP certificates ((M), (C), (Y) for both twin sides, the cover check, the pair table without `(root, root)`; one
-- `decide +kernel` each) for the blocked member `%s` (R68 §1.3, row %s) at the four kernel twin pairs; by
-- `TwinPP.not_joinable_of_checks` the twin
-- fillings of `back %s` are not joinable (C72 there). Data: fixture `probes/stage532_ppcert_fixture.json`.
-- (Each member file imports the previous one only so that `lake` checks the heavy files one at a time.)
import CombinatorCalculusPlayground.Universality.%s

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000

namespace TwinPPCerts

open C45 (GT Tm)
open TwinPP (pairOKF at2 coverOK ofT sidesOK not_joinable_of_checks)
open TwinObstr (toY)
''' % (nm, nm, nm[1:], nm, prev_module(nm))


def prev_module(nm):
    k = int(nm[1:])
    return 'TwinPPCerts' if k == 1 else 'TwinPPCertsB%d' % (k - 1)


def emit_pair(p):
    t1n, t2n, tp = PAIR_TWINS[p]
    return ['/-- the twin pair %s passes the filler checks [kernel] and is a kernel twin pair. -/' % p,
            'theorem sides_%s : sidesOK %s %s = true := by decide +kernel\n' % (p, t1n, t2n),
            'theorem pair_%s : C43P.TwinPair %s %s ∧ sidesOK %s %s = true := ⟨%s, sides_%s⟩\n'
            % (p, t1n, t2n, t1n, t2n, tp, p)]


def emit_member(nm, term):
    t = R5.parse(term)
    return ['/-- `%s` = `%s` (%d leaves). -/' % (nm, term, R5.size(t)),
            'def %s : Tm := %s\n' % (nm, D.lean_dot(t)),
            '/-- `%s` with the hole as `c 0`. -/' % nm,
            'def C0_%s : GT Nat := %s\n' % (nm, gt_lit(t)),
            'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, nm)]


def emit_aut(tag, c, with_table=True):
    gl, G = I.lean_groups(c['trans'], c['nstates'])
    assert sorted((i, a, b) for i, g in enumerate(G) for a, b in g) == sorted(map(tuple, c['trans']))
    L = ['/-- `%s` (`%s`): %d states, %d transitions, K = %d, grouped by source state. -/'
         % (tag, c['source'], c['nstates'], len(c['trans']), c['K']),
         'def G_%s : List (List (Nat × Nat)) := %s\n' % (tag, gl)]
    if with_table:
        R, rows, rounds = least_table(c)
        L += ['/-- the least pair table of `%s` (%d pairs, %d rounds; computed in Python, checked closed in the kernel). -/'
              % (tag, len(R), rounds),
              'def R2_%s : List (List (List Nat)) := %s\n' % (tag, lean_chunks(rows, lambda r: '[' + ', '.join(map(str, r)) + ']')),
              '/-- the transitions of `%s` in chunks of 32 (lookup `at2`). -/' % tag,
              'def G2_%s : List (List (List (Nat × Nat))) := %s\n'
              % (tag, lean_chunks(G, lambda g: '[' + ', '.join('(%d, %d)' % e for e in g) + ']'))]
    return L


def sides_args(p):
    t1n, t2n, _ = PAIR_TWINS[p]
    return '(ofT %s) (ofT %s)' % (t1n, t2n)


CHECKS = ['mem', 'closed', 'y1', 'y2', 'cover', 'pp']


def checks(tag, c, nm, p):
    """the six Boolean facts of `TwinPP.not_joinable_of_checks`, one `decide +kernel` each."""
    t1n, t2n, _ = PAIR_TWINS[p]
    r = check(c)
    d = 'TwinInv.flatFrom 0 G_%s' % tag
    return ['/-- (M) [kernel]. -/',
            'theorem mem_%s : TwinInv.memOK (%s) %d (toY C0_%s) = true := by decide +kernel\n' % (tag, d, c['root'], nm),
            '/-- (C), %d redex matches [kernel]. -/' % r['matches'],
            'theorem closed_%s : TwinInv.closedOKG G_%s = true := by decide +kernel\n' % (tag, tag),
            '/-- (Y) for both twin sides, %d y-rule matches [kernel]. -/' % r['y_matches'],
            'theorem y1_%s : TwinObstr.yRuleOK (%s) (ofT %s) = true := by decide +kernel\n' % (tag, d, t1n),
            'theorem y2_%s : TwinObstr.yRuleOK (%s) (ofT %s) = true := by decide +kernel\n' % (tag, d, t2n),
            '/-- the chunked transitions cover the grouped ones [kernel]. -/',
            'theorem cover_%s : coverOK G_%s G_%s.length (at2 [] G2_%s) = true := by decide +kernel\n' % (tag, tag, tag, tag),
           ] + pp_parts(tag, c, p, r)


CHUNK = 200   # source states per closure part (one `decide +kernel` each)


def pp_parts(tag, c, p, r):
    """PP in parts: seeds, the closure over source-state ranges of CHUNK (`TwinPP.closedOn`), the root pair."""
    n = c['nstates']; d = 'TwinInv.flatFrom 0 G_%s' % tag
    g, rh = 'at2 [] G2_%s' % tag, 'at2 [] R2_%s' % tag
    parts = [(s, min(CHUNK, n - s)) for s in range(0, n, CHUNK)]
    L = ['/-- PP, seeds [kernel]. -/',
         'theorem seeds_%s : TwinPP.seedsOKF (%s) %s (%s) = true := by decide +kernel\n' % (tag, d, sides_args(p), rh),
         'theorem range_%s : List.range G_%s.length = %s := by decide +kernel\n'
         % (tag, tag, ' ++ '.join('List.range\' %d %d' % e for e in parts))]
    for i, (s0, k) in enumerate(parts):
        L += ['/-- PP, closure on the source states %d–%d [kernel]. -/' % (s0, s0 + k - 1),
              'theorem cl%d_%s : TwinPP.closedOn (List.range\' %d %d) (%s) (%s) = true := by decide +kernel\n'
              % (i, tag, s0, k, g, rh)]
    L += ['/-- PP: the table (%d pairs) has the seeds, is closed, and avoids `(%d, %d)` [kernel]. -/'
          % (r['R_size'], c['root'], c['root']),
          'theorem pp_%s : pairOKF (%s) G_%s.length (%s) (%s) %s %d = true :=' % (tag, d, tag, g, rh, sides_args(p), c['root']),
          '  TwinPP.pairOKF_intro seeds_%s (by' % tag,
          '    rw [TwinPP.pairClosedF_eq, range_%s]' % tag,
          ('    simp only [TwinPP.closedOn_append, %s, Bool.and_self]) (by decide)\n'
           % ', '.join('cl%d_%s' % (i, tag) for i in range(len(parts))) if len(parts) > 1 else
           '    exact cl0_%s) (by decide)\n' % tag)]
    return L


def emit_cert(c):
    nm, p = c['name'], c['pair']
    tag = '%s_%s' % (nm, p)
    t1n, t2n, _ = PAIR_TWINS[p]
    L = emit_aut(tag, c)
    L += checks(tag, c, nm, p)
    L += ['/-- **`%s` is separated for %s** [kernel] (Proposition PP; C72 at this instance): the twin fillings of\n'
          '`back %s` are not joinable. -/' % (nm, p, nm),
          'theorem sep_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s) := by' % (tag, nm, t1n, nm, t2n),
          '  rw [← ctx_%s]' % nm,
          '  exact not_joinable_of_checks sides_%s %s\n' % (p, ' '.join('%s_%s' % (k, tag) for k in CHECKS))]
    return L


def emit_yy(c):
    """the (y, y) control at one certificate (emitted in its member file)."""
    L = []
    L += [
          '/-- the forbidden `(y, y)` seed puts `(root, root)` back [kernel] (R69 §4.3 remark): at `b1` / P3, every closed table\n'
          'containing `(0, 0)` and `(1, 1)` contains `(root, root)` (generic `TwinPP.yy_root`: the diagonal of `C₀[y]`). -/',
          'theorem yy_b1_P3 {ρ : Nat → List Nat} (hc : TwinPP.pairClosedF G_b1_P3.length (at2 [] G2_b1_P3) ρ = true)',
          '    (h00 : (ρ 0).contains 0 = true) (h11 : (ρ 1).contains 1 = true) : (ρ %d).contains %d = true :=' % (c['root'], c['root']),
          '  TwinPP.yy_root (TwinPP.covers_of_coverOK cover_b1_P3) (TwinInv.memOK_sound mem_b1_P3) hc h00 h11\n',
          '/-- … and the certificate\'s table indeed avoids the `(y, y)` pair [kernel]. -/',
          'theorem yy_b1_P3_seed : (at2 [] R2_b1_P3 1).contains 1 = false := by decide\n']
    return L


def emit_controls(fx):
    L = ['-- ## Controls\n']
    for c in fx['acc']:
        tag = 'acc_' + c['source'].split('/')[-1].split('_')[1]
        t = R5.parse(c['term'])
        pt = pure_root_term(c)
        _, _, rounds = least_table(c)
        L += ['/-- H-accepted control `%s` (%s). -/' % (c['term'], c['pair']),
              'def %s : Tm := %s\n' % (tag, D.lean_dot(t)),
              'theorem %s_acc : CertAut.Hacc (C45.back %s) = true := by decide +kernel\n' % (tag, tag)]
        L += emit_aut(tag, c, with_table=False)
        L += ['/-- the H-accepted control fails PP [kernel]: (M), (C), (Y) hold and `pairOK` with fuel %d is false (that the\n'
              'least table contains `(root, root)` is checked in Python; `_noPP` shows no table passes). -/' % (rounds + 2),
              'theorem %s_fails : TwinInv.memOK (TwinInv.flatFrom 0 G_%s) %d %s = true ∧ TwinInv.closedOKG G_%s = true ∧'
              % (tag, tag, c['root'], tag, tag),
              '    yRuleOK (TwinInv.flatFrom 0 G_%s) (ofT %s) = true ∧ yRuleOK (TwinInv.flatFrom 0 G_%s) (ofT %s) = true ∧'
              % (tag, PAIR_TWINS[c['pair']][0], tag, PAIR_TWINS[c['pair']][1]),
              '    pairOK G_%s %s %d %d = false := by decide +kernel\n' % (tag, sides_args(c['pair']), c['root'], rounds + 2),
              '/-- … and no table passes (review m1) [kernel]: the pure term `%s` is in `L(root)`. -/' % R5.show(pt),
              'theorem %s_noPP (Rr : List (List Nat)) : pairOKR G_%s %s %d Rr = false :=' % (tag, tag, sides_args(c['pair']), c['root']),
              '  TwinPP.no_pairOKR_of_pure (t := %s) rfl (by decide +kernel) Rr\n' % D.lean_dot(pt)]
    c = fx['noy']; tag = 'noy_%s_%s' % (c['name'], c['pair'])
    L += emit_aut(tag, c, with_table=False)
    L += ['/-- mutation control (Stage 530 `noy`): the same completion without the y-closure passes (C) but fails (Y), so\n'
          '`TwinPP.not_joinable_of_checks` does not apply [kernel]. -/',
          'theorem noy_fails : TwinInv.closedOKG G_%s = true ∧ TwinObstr.yRuleOK (TwinInv.flatFrom 0 G_%s) (ofT %s) = false :='
          % (tag, tag, PAIR_TWINS[c['pair']][1]),
          '  by decide +kernel\n']
    c = fx['pos']; tag = 'pos_%s_%s' % (c['name'], c['pair'])
    t1n, t2n, _ = PAIR_TWINS[c['pair']]
    L += emit_member('t1', c['term'])
    L += emit_aut(tag, c)
    L += ['-- positive control: t₁ (separated for %s, `TwinInvSepCerts.sep_t1_%s`) also passes PP [kernel] — consistent.\n'
          % (c['pair'], c['pair']),
         ]
    L += checks(tag, c, 't1', c['pair'])
    L += ['theorem pos_sep : ¬ Joinable (fill (C45.back t1) %s) (fill (C45.back t1) %s) := by' % (t1n, t2n),
          '  rw [← ctx_t1]',
          '  exact not_joinable_of_checks sides_%s %s\n' % (c['pair'], ' '.join('%s_%s' % (k, tag) for k in CHECKS))]
    return L


def file_of(nm):
    return os.path.join(U, 'TwinPPCerts%s.lean' % nm.upper())


BASE = os.path.join(U, 'TwinPPCerts.lean')


def build(fx, names=None):
    out = {}
    if names is None or 'base' in names:
        L = [HEAD_BASE]
        for p in PAIRS: L += emit_pair(p)
        for nm, term in MEMBERS:
            L += emit_member(nm, term)
            L += ['/-- `%s` is an H-rejected one-`Y` term [kernel]. -/' % nm,
                  'theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false := by decide +kernel\n'
                  % (nm, nm, nm)]
        L += emit_controls(fx)
        L.append('end TwinPPCerts\n')
        out[BASE] = '\n'.join(L)
    for nm, _ in MEMBERS:
        if names is not None and nm not in names: continue
        L = [member_head(nm)]
        for c in fx['certs']:
            if c['name'] == nm:
                L += emit_cert(c)
                if (nm, c['pair']) == ('b1', 'P3'): L += emit_yy(c)
        L.append('end TwinPPCerts\n')
        out[file_of(nm)] = '\n'.join(L)
    return out


def run_checks(fx):
    res = {'%s_%s' % (c['name'], c['pair']): check(c) for c in fx['certs']}
    for c in fx['acc']:
        r = check(dict(c, name='acc'))
        res['acc:' + c['term']] = dict(r, ok=r['mem'] and r['closure_failures'] == 0 and r['y_failures'] == 0
                                       and r['rootroot'] and pure_root_term(c) is not None)
    n = check(fx['noy'])
    res['noy'] = dict(n, ok=n['y_failures'] > 0 and n['closure_failures'] == 0)
    p = check(fx['pos'])
    res['pos'] = dict(p, ok=p['ok'])
    return res


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check', 'fixture'): print(USAGE); return 2
    if argv[1] == 'fixture':
        fx = build_fixture()
        json.dump(fx, open(FIXTURE, 'w'), separators=(',', ':'))
        print('wrote', os.path.relpath(FIXTURE, D.ROOT), len(fx['certs']), 'certs'); return 0
    fx = load_fixture()
    res = run_checks(fx)
    for k, r in res.items(): print(k, r, flush=True)
    if not all(r['ok'] for r in res.values()): return 1
    if argv[1] == 'emit':
        for path, text in build(fx).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, D.ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
