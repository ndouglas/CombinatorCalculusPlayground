# Stage 537: one-sided certificates (R72 §1.3, `hcert`) pinned in the kernel — a Python checker and the emitter of the
# decide-checked Lean file `CombinatorCalculusPlayground/Universality/TwinPStarCerts.lean`.
#
# A one-sided certificate for H_s of an H-rejected one-hole context C and a P1-P4 pair (tau1, tau2) is a Stage 528 tree
# automaton (leaf S -> 0, y -> 1, transitions (q1, q2, q)) for the PURE term C[tau_{3-s}] with
#   (M) C[tau_{3-s}] has a run into the root                           (`TwinPPA.runsT` on `sub tau (toY C0)`);
#   (C) Stage 528's closure                                            (`TwinPPA.closedT`);
#   (A) no run state of tau_s is the argument of a transition          (`TwinPPA.argFreeT`);
#   (R) the root is not a run state of tau_s.
# `TwinPStar.oneOK` is the conjunction (with the table check `TwinPPA.outOK`); `TwinPStar.h1_of_oneOK` turns it into H_s
# (no reduct of C[tau_{3-s}] contains tau_s unapplied) and Theorem A* (`TwinPStar.not_joinable_of_oneOK` / `…₂`) into
# the non-joinability of C[tau1], C[tau2]. No y-rule, no M-labelling, no pair table.
# Data: the committed fixture probes/stage537_onesided_fixture.json — certificates regenerated with the Stage 534
# completion engine `fc` (mode 5, K = 1) on the pure filling, as R72's `hcert.py` did (R72 deleted its automata after
# checking, review n1), for a fixed list of instances taken from R72's `out/hcert_sample*.jsonl` (untracked).
# Control (computed here, no fc): the C74 context S (S (S tau1) (S tau2)) y at P1 — the subterm automaton of its
# normal pure filling passes the table, (M) and (C), but tau1 is an argument: the one-sided check rejects it.
# CLI:  python3 probes/stage537_onesided.py emit       (re-checks, then writes the Lean file)
#       python3 probes/stage537_onesided.py check      (re-checks only; exit 1 on a failure)
#       python3 probes/stage537_onesided.py fixture    (regenerates the certificates with fc: $S537_FC, default
#           probes/prototypes/stage534/fc, with its tab35.txt / m40.txt beside it)
import json, os, subprocess, sys, tempfile

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage535_acert as A

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage537_onesided_fixture.json')
OUT = os.path.join(D.U, 'TwinPStarCerts.lean')
USAGE = 'usage: stage537_onesided.py emit|check|fixture'
FC = os.environ.get('S537_FC', os.path.join(HERE, 'prototypes', 'stage534', 'fc'))
SIDES = ['twin₁', 'twin₂', 'twinP2₁', 'twinP2₂', 'twinP3₁', 'twinP3₂', 'twinP4₁', 'twinP4₂']

# (term, pair, side): side H1 = the certificate is on C[tau2] and forbids tau1; H2 = on C[tau1], forbids tau2.
# The first three terms are pinned at the same pair in Stage 535 (TwinPPACerts*, Lemma M + Proposition A); the other
# seven are not pinned in Stage 535.  All are from R72's hcert samples (`hcert_sample*.jsonl`, proved there).
INSTANCES = [
    ('S (S (S S)) (S S) (S y (S (S (S S)) (S (S S)) (S S)))', 'P2', 'H2'),
    ('S (S (S S)) (S y) (S (S S) (S S) (S (S S) (S S)))', 'P1', 'H1'),
    ('S (S (S (S S S (S y)))) (S S) (S (S S) (S S))', 'P4', 'H1'),
    ('S (S (S S S)) S (S S S) S S y', 'P4', 'H1'),
    ('S (S (S (S (S (S (S S) (S S) y)))))', 'P3', 'H2'),
    ('S (S S S) (S S) (S (S S S)) S y', 'P3', 'H1'),
    ('S (S S (S S S (S (S S)) y)) S', 'P3', 'H2'),
    ('S S S S S (S (S S S) S y (S S))', 'P1', 'H1'),
    ('S S (S S (S S) (S (S S S)) y)', 'P2', 'H2'),
    ('S (S S S) (S S (S S)) S (S y)', 'P1', 'H1'),
]


def fill(t, X):
    return X if t == 'y' else t if t == 'S' else (fill(t[0], X), fill(t[1], X))


def sides_of(pair, side):
    """(tau_fill, tau_forbidden) as strings and as Lean names."""
    t1, t2, _ = A.pairs()[pair]
    n1, n2 = A.PAIR_TWINS[pair]
    return (t2, t1, n2, n1) if side == 'H1' else (t1, t2, n1, n2)


def load_fixture():
    return json.load(open(FIXTURE))


def unflat(e):
    c = dict(e)
    t = e['trans']
    c['trans'] = [t[i:i + 3] for i in range(0, len(t), 3)]
    return c


def pinned535():
    fx = A.load_fixture()
    return {(R5.parse(c['term']), c['pair']): c['name'] for c in fx['certs']}


# ---------------- the checks (transcribing TwinPStar.oneOK) ----------------
def check(c):
    t = R5.parse(c['term'])
    tf, tb, _, _ = sides_of(c['pair'], c['side'])
    pure = fill(t, R5.parse(tf))
    out = I.index(c['trans'])
    r = {'mem': c['root'] in I.run_states(out, pure)}
    r['matches'], fails = I.closure(c['trans'])
    r['closure_failures'] = len(fails)
    r['runs_tau'] = len(I.run_states(out, R5.parse(tb)))
    r['A'] = A.arg_free(c, tb)
    r['root_hit'] = c['root'] in I.run_states(out, R5.parse(tb))
    r['h_rejected'] = A.one_y(t) and not A.macc(A.mv(t))
    r['side_mv4'] = A.mv(R5.parse(tb)) == 4
    r['states_ok'] = c['nstates'] >= 2 and all(max(e) < c['nstates'] for e in c['trans'])
    r['ok'] = (r['mem'] and r['closure_failures'] == 0 and r['A'] and not r['root_hit'] and r['h_rejected']
               and r['side_mv4'] and r['states_ok'])
    return r


# ---------------- the fixture (fc) ----------------
def run_fc(pure, t1, t2, mode=5, K=1, secs=30):
    d = os.path.dirname(FC)
    fd, fn = tempfile.mkstemp(suffix='.json'); os.close(fd)
    p = subprocess.run([FC, str(K), '20000000', str(secs), R5.show(pure), t1, t2, fn, str(mode),
                        os.path.join(d, 'tab35.txt'), os.path.join(d, 'm40.txt')], capture_output=True, text=True)
    summ = json.loads(p.stdout.strip().splitlines()[-1])
    c = json.load(open(fn)) if summ.get('closed') else None
    os.remove(fn)
    return summ, c


def build_fixture():
    pin = pinned535()
    certs = []
    for k, (term, pair, side) in enumerate(INSTANCES, 1):
        t = R5.parse(term)
        t1, t2, _ = A.pairs()[pair]
        tf, tb, _, _ = sides_of(pair, side)
        summ, c = run_fc(fill(t, R5.parse(tf)), t1, t2)
        assert c is not None, (term, pair, summ)
        trans = [list(e) for e in c['trans']]
        n = max(2, 1 + max(max(e) for e in trans))
        e = {'name': 'hc%d' % k, 'term': term, 'pair': pair, 'side': side, 'mode': 5, 'K': 1, 'nstates': n,
             'root': c['root'], 'pinned535': pin.get((t, pair)), 'trans': [x for e3 in trans for x in e3]}
        r = check(unflat(e))
        assert r['ok'], (term, pair, side, r)
        e['matches'] = r['matches']
        certs.append(e)
        print(e['name'], pair, side, len(trans), 'transitions', r['matches'], 'matches', 'runs_tau', r['runs_tau'],
              flush=True)
    prov = ('Stage 537 fixture: one-sided certificates (R72 §1.3, hcert) for %d instances of R72\'s '
            'probes/prototypes/stage536/out/hcert_sample*.jsonl (untracked; proved there, automata not saved, review '
            'n1), regenerated with the Stage 534 completion engine probes/prototypes/stage534/fc (mode 5, K = 1, '
            '30 s, transcap 20,000,000) on the pure filling C[tau_{3-s}]. Three are pinned at the same pair in '
            'Stage 535 (pinned535 = their Stage 535 name), seven are not. Leaf S -> 0, y -> 1; trans is the flat list '
            'q1, q2, q, q1, ...; matches = redex matches of the closure check.' % len(certs))
    return {'provenance': prov, 'certs': certs}


# ---------------- the C74 control (subterm automaton of a normal pure term) ----------------
def subterm_automaton(t):
    """states 0 = S, 1 = y (unused), 2.. = the distinct application subterms of t; transitions = the app nodes."""
    ids = {'S': 0}; trans = []

    def go(u):
        if u in ids: return ids[u]
        a, b = go(u[0]), go(u[1])
        if u not in ids:
            ids[u] = len(ids) + 1
            trans.append([a, b, ids[u]])
        return ids[u]
    root = go(t)
    return {'nstates': len(ids) + 1, 'root': root, 'trans': trans}


def c74_control():
    t1, t2, _ = A.pairs()['P1']
    a, b = R5.parse(t1), R5.parse(t2)
    ctx = (('S', (('S', ('S', a)), ('S', b))), 'y')
    pure = fill(ctx, b)
    c = subterm_automaton(pure)
    c.update(term=R5.show(ctx), pair='P1', side='H1')
    return c


def c74_check(c):
    t1, t2, _ = A.pairs()['P1']
    out = I.index(c['trans'])
    pure = fill(R5.parse(c['term']), R5.parse(t2))
    m, fails = I.closure(c['trans'])
    return {'mem': c['root'] in I.run_states(out, pure), 'closure_failures': len(fails), 'A': A.arg_free(c, t1),
            'matches': m}


# ---------------- Lean emission ----------------
HEAD = '''-- generated by probes/stage537_onesided.py emit; do not edit by hand
--! # Stage 537: one-sided certificates (R72 §1.3) pinned in the kernel
-- %d instances (%s). Each: the H-rejected context `C0_*` (`*_rej`), an automaton for the **pure** filling
-- `C[τ^{3-s}]` as a lookup table `T2_*` (`TwinPPA.tlit`) with adjacency lists `O_*`, one `decide +kernel` per check —
-- the table (`out_*`), (M) for the pure filling (`mem_*`), (C) (`closed_*`), no run state of `τ^s` in argument position
-- (`arg_*`) or at the root (`root_*`) —, `TwinPStar.oneOK` (`one_*`), and the separation `sep_*` by
-- `TwinPStar.not_joinable_of_oneOK` (H₁) / `…₂` (H₂): Theorem A* with the certificate for H_s. No y-rule, no
-- M-labelling, no pair table. Each instance also has its `Tm` (`hcN`), the tie `ctx_*` to `C45.back`, the one-`Y` check
-- (`*_oneY`) and the separation in the C61 form (`sepB_*`). The certificates are **vacuous** (`vac_*`: `τ^s` has no run
-- state at all, [kernel]): they certify that `τ^s` never occurs in a reduct of `C[τ^{3-s}]` (R72 review n1).
-- Control (`ctl74_*`): the C74 context `S (S (S τ¹) (S τ²)) y` at P1 — the subterm automaton of its normal pure filling
-- `C[τ²]` passes the table, (M) and (C), but `τ¹` is an argument, so the one-sided check is false (as
-- `TwinPStar.c74_oneOK_false` proves for every table) — the trivial case, H₁ false at the empty reduction.
-- Control (`toy_*`): a non-vacuous toy certificate (`y S S`, τ¹ = `S S` has a run, only applied) passes and proves H₁;
-- its two mutants (τ¹'s state in argument position; the root a run state of τ¹) are rejected by the check.
-- Data: fixture `probes/stage537_onesided_fixture.json`.
import CombinatorCalculusPlayground.Universality.TwinPStar

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace TwinPStarCerts

open C45 (GT Tm)
open TwinPP (at2 ofT sub)
open TwinObstr (toY)
open TwinElim.Lit
'''


def pside(name):
    """the accessor of `TwinPStar.pside_all` for a side."""
    i = SIDES.index(name)
    return 'TwinPStar.pside_all' + '.2' * i + ('.1' if i < 7 else '')


def emit_term(nm, term, note):
    """the term block of an instance: `Tm`, context, `C45.back` tie, one-hole check, H-rejection."""
    t = R5.parse(term)
    return ['/-- `%s` = `%s` (%d leaves).%s -/' % (nm, term, R5.size(t), note),
            'def %s : Tm := %s\n' % (nm, D.lean_dot(t)),
            'def C0_%s : GT Nat := %s\n' % (nm, A.gt_lit(t)),
            'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, nm),
            '/-- `%s` is a one-`Y` (one-hole) term [kernel]. -/' % nm,
            'theorem %s_oneY : TwinGK.oneYP %s = true := by decide +kernel\n' % (nm, nm),
            '/-- `%s` is H-rejected [kernel]. -/' % nm,
            'theorem %s_rej : CertAut.Hacc (TwinEQ.toCtx C0_%s) = false := by decide +kernel\n' % (nm, nm)]


def emit_cert_body(c, label, runs=None):
    """the certificate block: table, the five checks, `oneOK`, the separation (`sep_*`, `sepB_*`). `runs = None`: the
    certificate is vacuous (`vac_*`: the forbidden side has no run state); otherwise `runs` is the forbidden side's run
    state list (`runs_*`, a non-vacuous certificate)."""
    nm, p, s = c['name'], c['pair'], c['side']
    tag = '%s_%s_%s' % (nm, p, s)
    tf, tb, nf, nb = sides_of(p, s)
    n1, n2 = A.PAIR_TWINS[p]
    n = c['nstates']; T_ = '(TwinPPA.tlit T2_%s)' % tag; O_ = '(at2 [] O_%s)' % tag
    tl, T = A.emit_tab(tag, c, None, 'one-sided for %s: on `C[%s]`, forbids `%s`; %s'
                       % ({'H1': 'H₁', 'H2': 'H₂'}[s], nf, nb, label))
    L = list(tl)
    parts = A.close_parts(c, T)
    L += ['theorem n_%s : 2 ≤ %d := by decide\n' % (tag, n),
          '/-- the adjacency lists are the table rows, targets are states [kernel]. -/',
          'theorem out_%s : TwinPPA.outOK %d T2_%s %s = true := by decide +kernel\n' % (tag, n, tag, O_),
          '/-- (M) for the pure filling `C[%s]` [kernel]. -/' % nf,
          'theorem mem_%s : (TwinPPA.runsT %s (sub (ofT %s) (toY C0_%s))).contains %d = true := by decide +kernel\n'
          % (tag, T_, nf, nm, c['root'])]
    if len(parts) == 1:
        L += ['/-- (C), %d redex matches [kernel]. -/' % parts[0][2],
              'theorem closed_%s : TwinPPA.closedT %s %s (List.range %d) = true := by decide +kernel\n'
              % (tag, T_, O_, n)]
    else:
        L += ['theorem range_%s : List.range %d = %s := by decide +kernel\n'
              % (tag, n, ' ++ '.join('List.range\' %d %d' % e[:2] for e in parts))]
        for i, (s0, k, wk) in enumerate(parts):
            L += ['/-- (C) for the first argument states %d–%d, %d redex matches [kernel]. -/' % (s0, s0 + k - 1, wk),
                  'theorem cl%d_%s : TwinPPA.closedT %s %s (List.range\' %d %d) = true := by decide +kernel\n'
                  % (i, tag, T_, O_, s0, k)]
        L += ['/-- (C) [kernel]. -/',
              'theorem closed_%s : TwinPPA.closedT %s %s (List.range %d) = true := by' % (tag, T_, O_, n),
              '  rw [range_%s]' % tag,
              '  simp only [TwinPPA.closedT_append, %s, Bool.and_self]\n'
              % ', '.join('cl%d_%s' % (i, tag) for i in range(len(parts)))]
    L += ['/-- no run state of `%s` is an argument [kernel]. -/' % nb,
          'theorem arg_%s : TwinPPA.argFreeT %d %s (ofT %s) = true := by decide +kernel\n' % (tag, n, T_, nb),
          '/-- the root is not a run state of `%s` [kernel]. -/' % nb,
          'theorem root_%s : (TwinPPA.runsT %s (ofT %s)).contains %d = false := by decide +kernel\n'
          % (tag, T_, nb, c['root'])]
    if runs is None:
        L += ['/-- **vacuity** [kernel]: `%s` has no run state at all in this automaton, so the certificate shows that `%s`\n'
              'never occurs in a reduct of the pure filling (R72 review n1). -/' % (nb, nb),
              'theorem vac_%s : TwinPPA.runsT %s (ofT %s) = [] := by decide +kernel\n' % (tag, T_, nb)]
    else:
        L += ['/-- **non-vacuous** [kernel]: `%s` has the run state(s) %s, never an argument and not the root. -/'
              % (nb, ', '.join(map(str, runs))),
              'theorem runs_%s : TwinPPA.runsT %s (ofT %s) = [%s] := by decide +kernel\n'
              % (tag, T_, nb, ', '.join(map(str, runs)))]
    L += ['/-- the one-sided check [kernel]. -/',
          'theorem one_%s : TwinPStar.oneOK %d T2_%s %s %d C0_%s %s %s = true :=' % (tag, n, tag, O_, c['root'], nm, nb, nf),
          '  TwinPStar.oneOK_intro out_%s mem_%s closed_%s arg_%s root_%s\n' % (tag, tag, tag, tag, tag),
          '/-- **`%s` is separated for %s by a one-sided certificate** [kernel] (%s + Theorem A*): the two twin\n'
          'fillings are not joinable. -/' % (nm, p, {'H1': 'H₁', 'H2': 'H₂'}[s]),
          'theorem sep_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) %s) (fill (TwinEQ.toCtx C0_%s) %s) :=' % (tag, nm, n1, nm, n2),
          '  TwinPStar.not_joinable_of_oneOK%s %s %s.1 %s_rej n_%s one_%s\n'
          % ('' if s == 'H1' else '₂', pside(nb), pside(nf), nm, tag, tag),
          '/-- the separation in the Stage 535 / C61 form, on `C45.back %s` [kernel]. -/' % nm,
          'theorem sepB_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s) := by' % (tag, nm, n1, nm, n2),
          '  rw [← ctx_%s]' % nm,
          '  exact sep_%s\n' % tag]
    return L


def emit_cert(c):
    nm, p, s = c['name'], c['pair'], c['side']
    pin = (' Pinned at %s in Stage 535 as `%s_%s` (Lemma M + Proposition A).' % (p, c['pinned535'], p)
           if c['pinned535'] else ' Not pinned in Stage 535.')
    return (['-- ### `%s` at %s, %s' % (nm, p, s)] + emit_term(nm, c['term'], pin)
            + emit_cert_body(c, 'fc mode %d, K = %d' % (c['mode'], c['K'])))


def emit_control():
    c = c74_control()
    tag = 'ctl74'
    n = c['nstates']; T_ = '(TwinPPA.tlit T2_%s)' % tag; O_ = '(at2 [] O_%s)' % tag
    L = ['-- ## Control: the C74 context at P1\n',
         '/-- the C74 context `S (S (S twin₁) (S twin₂)) y` (`TwinPStar.c74`). -/',
         'def C0_ctl74 : GT Nat := TwinPStar.c74 twin₁ twin₂\n']
    L += A.emit_tab(tag, c, None, 'the subterm automaton of the normal pure filling `C[twin₂]`: states = its subterms')[0]
    L += ['/-- **the trivial rejection** [kernel]: the subterm automaton of the C74 filling `C[twin₂]` passes the\n'
          'table, (M) and (C), but a run state of `twin₁` is an argument, so `oneOK` is false. On this context `twin₁`\n'
          'is an argument of the term itself (H₁ is false at the empty reduction), so no certificate could pass; the\n'
          'check-level rejections are the toy mutants `toy_mut`, `toy_root` below. -/',
          'theorem ctl74_checks : TwinPPA.outOK %d T2_%s %s = true ∧' % (n, tag, O_),
          '    (TwinPPA.runsT %s (sub (ofT twin₂) (toY C0_ctl74))).contains %d = true ∧' % (T_, c['root']),
          '    TwinPPA.closedT %s %s (List.range %d) = true ∧ TwinPPA.argFreeT %d %s (ofT twin₁) = false ∧' % (T_, O_, n, n, T_),
          '    TwinPStar.oneOK %d T2_%s %s %d C0_ctl74 twin₁ twin₂ = false := by decide +kernel\n' % (n, tag, O_, c['root']),
          '/-- the same rejection, from the generic `TwinPStar.c74_oneOK_false` [kernel]. -/',
          'theorem ctl74_generic : TwinPStar.oneOK %d T2_%s %s %d C0_ctl74 twin₁ twin₂ = false :=' % (n, tag, O_, c['root']),
          '  (TwinPStar.c74_oneOK_false TwinPStar.pside_all.1.1 TwinPStar.pside_all.2.1.1 (by decide)).1\n']
    L += TOY
    return L


TOY = ['-- ## Control: a non-vacuous one-sided certificate (toy; Stage 537 review n1)\n',
       '/-- the toy context `y S S` (τ² = `S`, τ¹ = `S S`; pure filling `S S S`). -/',
       'def toyC : GT Nat := .app (.app (.c 0) .S) .S\n',
       '/-- states 0 = `S`, 2 = `S S`, 3 = `S S S`; transitions (0, 0, 2), (2, 0, 3); root 3. -/',
       'def toyT : List (List (List (List Nat))) := [[[[2]]], [], [[[3]]], []]\n',
       'def toyO : List (List (List (Nat × Nat))) := [[[(0, 2)], [], [(0, 3)], []]]\n',
       '/-- τ¹ = `S S` **has** a run (state 2): the certificate is not vacuous [kernel]. -/',
       'theorem toy_runs : TwinPPA.runsT (TwinPPA.tlit toyT) (ofT (.app .S .S)) = [2] := by decide +kernel\n',
       '/-- the one-sided check passes: state 2 is never an argument and not the root [kernel]. -/',
       'theorem toy_one : TwinPStar.oneOK 4 toyT (at2 [] toyO) 3 toyC (.app .S .S) .S = true := by decide +kernel\n',
       '/-- **an applied-only presence certified** [kernel]: no reduct of `S S S` has `S S` unapplied. -/',
       'theorem toy_H1 : TwinPStar.H₁ toyC (.app .S .S) .S :=',
       '  TwinPStar.h1_of_oneOK (by decide) .S toy_one\n',
       '/-- mutant: transition (0, 2, 3) added, putting the run state 2 of τ¹ in argument position — rejected by the\n'
       'check [kernel]. -/',
       'def toyT\' : List (List (List (List Nat))) := [[[[2], [], [3]]], [], [[[3]]], []]\n',
       'def toyO\' : List (List (List (Nat × Nat))) := [[[(0, 2), (2, 3)], [], [(0, 3)], []]]\n',
       'theorem toy_mut : TwinPStar.oneOK 4 toyT\' (at2 [] toyO\') 3 toyC (.app .S .S) .S = false := by decide +kernel\n',
       '/-- mutant: the root is a run state of τ¹ (filling and context chosen so that (M) holds) — rejected [kernel]. -/',
       'theorem toy_root : TwinPStar.oneOK 4 toyT (at2 [] toyO) 2 (.c 0) (.app .S .S) (.app .S .S) = false := by decide +kernel\n']


def build(fx):
    names = ['%s_%s_%s' % (e['name'], e['pair'], e['side']) for e in fx['certs']]
    L = [HEAD % (len(names), ', '.join('`%s`' % x for x in names))]
    for e in fx['certs']: L += emit_cert(unflat(e))
    L += emit_control() + ['end TwinPStarCerts\n']
    return {OUT: '\n'.join(L)}


def run_checks(fx):
    res = {}
    for e in fx['certs']:
        res['%s_%s_%s' % (e['name'], e['pair'], e['side'])] = check(unflat(e))
    r = c74_check(c74_control())
    res['ctl74'] = dict(r, ok=r['mem'] and r['closure_failures'] == 0 and not r['A'])
    return res


def main(argv):
    if len(argv) < 2 or argv[1] not in ('emit', 'check', 'fixture'): print(USAGE); return 2
    if argv[1] == 'fixture':
        fx = build_fixture()
        json.dump(fx, open(FIXTURE, 'w'), separators=(',', ':'))
        print('wrote', os.path.relpath(FIXTURE, D.ROOT), len(fx['certs']), 'certs'); return 0
    fx = load_fixture()
    res = run_checks(fx)
    bad = [k for k, r in res.items() if not r['ok']]
    print(len(res), 'checked,', len(bad), 'failed', bad[:10], flush=True)
    if bad: return 1
    if argv[1] == 'emit':
        for path, text in build(fx).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, D.ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
