# Stage 550: R79's 13 H₂ separations at Θ(S (S (S S) S), S) pinned in the kernel — the emitter of the decide-checked
# Lean file `CombinatorCalculusPlayground/Universality/TwinH2Theta.lean` (promoting the untracked Stage 548 prototype
# probes/prototypes/stage548/lean/H2Theta.lean, `emit548.py`).
#
# τ¹ = Θ₁(X, S), τ² = Θ₂(X, S), X = S (S (S S) S) (the 12 / 19-leaf census TT pair; `TwinTT.tt_theta`). For each of the
# 13 H-rejected one-hole contexts C at which H₁ fails (R78 review m1), a one-sided certificate for H₂ (R73's `tac`,
# small-exact truncation, Pre*(τ²) protected): a tree automaton for the PURE filling C[τ¹] with (M), (C), and τ² with
# no run state at all (vacuous, so (A) and (R) hold trivially); `TwinPStar.not_joinable_of_oneOK₂` (Theorem A*, τ² a
# P*-side) gives ¬ Joinable C[τ¹] C[τ²]. Per context the certificate with the fewest redex matches is pinned.
# Twin-freeness (R79 review n4): TF₁ / TF₂ are exhaustive for contexts 0–3, 8, 9, 11, 12 and only capped (20,000
# reducts) for 4, 5, 6, 7, 10 [checked in Python, R78]; the separations do not use it.
# Controls (kernel): `ctl_k0_H1` — the k0 table read as an H₁ certificate (fails at (M): weak, R79 review n4);
# `ctl_arg` — the k0 table plus a run of τ² (its subterm automaton on fresh states) and one transition with τ²'s run
# state as an argument: (A) fails (`argFreeT = false`), so `oneOK` is false; `ctl_drop` — the k0 table with the first
# transition whose removal the checker rejects dropped. (R79's sharper control, the rejected (4, 1) table of context
# 6 / 10 / 11, has 42,854 transitions; it is not pinned.)
# Data: the committed fixture probes/stage550_h2theta_fixture.json, selected from R79's untracked certificates
# (probes/prototypes/stage548/out/cert_h2_*.json and out/alt/; directory $S550_SRC).
# CLI:  python3 probes/stage550_h2theta.py emit     (re-checks, then writes the Lean file)
#       python3 probes/stage550_h2theta.py check    (re-checks only; exit 1 on a failure)
#       python3 probes/stage550_h2theta.py fixture  (selects from $S550_SRC and writes the fixture)
import glob, json, os, sys

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage550_h2theta_fixture.json')
OUT = os.path.join(D.U, 'TwinH2Theta.lean')
SRC = os.environ.get('S550_SRC', os.path.join(HERE, 'prototypes', 'stage548', 'out'))
USAGE = 'usage: stage550_h2theta.py emit|check|fixture'


def sab(a, b):
    return (('S', a), b)


def theta(X, Y):
    return (sab(sab(('S', 'S'), Y), sab(X, Y)), sab(sab(Y, sab(X, Y)), sab((('S', 'S'), X), Y)))


X0 = ('S', (('S', ('S', 'S')), 'S'))
T1, T2 = theta(X0, 'S')
BS = T1[1]                    # B_s = S X S
CONTEXTS13 = ['S S S y Bs', 'S S Bs y Bs', 'S (S S S y Bs)', 'S (S S Bs y Bs)', 'Bs (S S S y Bs)', 'Bs (S S Bs y Bs)',
              'S S (Bs S) y Bs', 'S S (Bs Bs) y Bs', 'S S S y Bs S', 'S S S y Bs Bs', 'S S Bs S y Bs',
              'S S Bs y Bs S', 'S S Bs y Bs Bs']
TF_CAPPED = {4, 5, 6, 7, 10}  # TF₁ / TF₂ only capped (20,000 reducts) in R78's hunt (R79 review n4)


def ctx(s):
    return R5.parse(s.replace('Bs', '(' + R5.show(BS) + ')'))


def abbrev(t):
    return R5.show(t).replace(R5.show(BS), 'Bs')


# ---------------- the check (transcribing TwinPStar.oneOK with τ¹ filled, τ² forbidden) ----------------
def check(c):
    t = R5.parse(c['term'])
    pure = O.fill(t, T1)
    out = I.index(c['trans'])
    r = {'mem': c['root'] in I.run_states(out, pure)}
    r['matches'], fails = I.closure(c['trans'])
    r['closure_failures'] = len(fails)
    rt = I.run_states(out, T2)
    r['runs_tau'] = len(rt)
    r['A'] = not any(b in rt for _, b, _ in c['trans'])
    r['root_hit'] = c['root'] in rt
    r['h_rejected'] = A.one_y(t) and not A.macc(A.mv(t))
    r['side_mv4'] = A.mv(T2) == 4
    r['states_ok'] = c['nstates'] >= 2 and all(max(e) < c['nstates'] for e in c['trans'])
    r['ok'] = (r['mem'] and r['closure_failures'] == 0 and r['A'] and not r['root_hit'] and r['h_rejected']
               and r['side_mv4'] and r['states_ok'])
    return r


# ---------------- the fixture ----------------
def select():
    ctxs = [ctx(s) for s in CONTEXTS13]
    best = {}
    files = sorted(glob.glob(os.path.join(SRC, 'cert_h2_*.json')) + glob.glob(os.path.join(SRC, 'alt', 'cert_h2_*.json')))
    for f in files:
        c = json.load(open(f))
        c['trans'] = [list(e) for e in c['trans']]
        t = R5.parse(c['term'])
        assert t in ctxs, f
        i = ctxs.index(t)
        r = check(c)
        if not r['ok']: continue
        key = (r['matches'], len(c['trans']), os.path.relpath(f, SRC))
        if i not in best or key < best[i][0]:
            best[i] = (key, c, os.path.relpath(f, SRC))
    assert sorted(best) == list(range(13)), sorted(best)
    certs = []
    for i in range(13):
        (m, _, _), c, src = best[i]
        certs.append({'name': 'k%d' % i, 'i': i, 'ctx': CONTEXTS13[i], 'term': c['term'], 'L': c['L'], 'K': c['K'],
                      'nstates': c['nstates'], 'root': c['root'], 'matches': m, 'tf_capped': i in TF_CAPPED,
                      'source': src, 'trans': [v for e in c['trans'] for v in e]})
    return certs


def build_fixture():
    certs = select()
    prov = ('Stage 550 fixture: R79 (Stage 548) one-sided H2 certificates at Theta(S (S (S S) S), S), one per H1-failing '
            'context (the 13 of R78 review m1), the accepted certificate with the fewest redex matches among the '
            'untracked probes/prototypes/stage548/out/cert_h2_*.json and out/alt/cert_h2_*.json (built by R73\'s tac, '
            'checked by stage538/check.py there and by stage550_h2theta.check here). Leaf S -> 0, y -> 1; trans flat '
            'q1, q2, q, ...; source = the file relative to out/; tf_capped = TF1 / TF2 only capped (R79 review n4).')
    return {'provenance': prov, 'certs': certs}


def load_fixture():
    return json.load(open(FIXTURE))


# ---------------- the controls ----------------
def ctl_arg(c):
    """`c` plus τ²'s subterm automaton on fresh states and a transition (0, q_τ², root): τ² has a run state, used as
    an argument."""
    n = c['nstates']
    st, trans = {'S': 0}, []

    def go(u):
        if u in st: return st[u]
        a, b = go(u[0]), go(u[1])
        q = n + len([k for k in st if k != 'S'])
        st[u] = q
        trans.append([a, b, q])
        return q
    qt = go(T2)
    return dict(c, name='ctl_arg', nstates=n + len(trans), trans=c['trans'] + trans + [[0, qt, c['root']]]), qt


def ctl_drop(c):
    """`c` with the first transition dropped whose removal the checker rejects."""
    for i in range(len(c['trans'])):
        d = dict(c, name='ctl_drop', trans=c['trans'][:i] + c['trans'][i + 1:])
        if not check(d)['ok']:
            return d, i
    raise AssertionError('no rejected drop')


# ---------------- Lean emission ----------------
HEAD = '''-- generated by probes/stage550_h2theta.py emit; do not edit by hand
--! # Stage 550: R79's 13 H₂ separations at Θ(S (S (S S) S), S) pinned in the kernel
-- τ¹ = `TwinSchemas.Θ₁ X S`, τ² = `TwinSchemas.Θ₂ X S`, X = `S (S (S S) S)` (the 12 / 19-leaf census pair; TT by the
-- tracked `TwinTT.tt_theta`, `tt`). For each of the 13 H-rejected one-hole contexts `C` at which H₁ fails at side 1
-- (R78 review m1, [checked in Python]), a one-sided certificate for H₂ (R73's `tac`, small-exact truncation, Pre*(τ²)
-- protected): a table automaton for the **pure** filling `C[τ¹]`, one `decide +kernel` per check — the table
-- (`out_*`), (M) (`mem_*`), (C) (`closed_*`, split by first argument state when large), (A) (`arg_*`), (R)
-- (`root_*`) —, `TwinPStar.oneOK` (`one_*`), H₂ (`h2_*`), and the separation `sep_*` by the tracked
-- `TwinPStar.not_joinable_of_oneOK₂` (Theorem A*, τ² a P*-side), with `sepB_*` on `C45.back`; `sep_all` conjoins them.
-- Every certificate is vacuous (`vac_*`: τ² has no run state) [kernel]; that τ² then occurs in no reduct of `C[τ¹]`
-- at all is the compositionality argument of the R79 review §2 [paper] — the separations do not use it.
-- Twin-freeness is not used either: TF₁ / TF₂ are exhaustive for k0–k3, k8, k9, k11, k12 and only capped (20,000
-- reducts) for k4–k7, k10 [checked in Python, R78] (R79 review n4).
-- Data: fixture `probes/stage550_h2theta_fixture.json` (from R79's untracked certificates). Prototype: Stage 548.
import CombinatorCalculusPlayground.Universality.TwinPStar
import CombinatorCalculusPlayground.Universality.TwinTT

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace TwinH2Theta

open C45 (GT Tm)
open TwinPP (at2 ofT sub)
open TwinObstr (toY)
open Term (S app)
open TwinElim.Lit

/-- `X = S (S (S S) S)`. -/
def X : Term := app S (app (app S (app S S)) S)
/-- τ¹ = `Θ₁ X S`. -/
def τ₁ : Term := TwinSchemas.Θ₁ X S
/-- τ² = `Θ₂ X S`. -/
def τ₂ : Term := TwinSchemas.Θ₂ X S

/-- the sides are the Python strings: τ¹ = `%s`, τ² = `%s` [kernel]. -/
theorem ofT_τ₁ : ofT τ₁ = %s := by decide
theorem ofT_τ₂ : ofT τ₂ = %s := by decide

/-- **τ¹, τ² are a TT pair** [kernel]: the tracked `TwinTT.tt_theta` at `X`, `Y = S`. -/
theorem tt : TwinTT.TT τ₁ τ₂ :=
  TwinTT.tt_theta (.app .S (.app (.app .S (.app .S .S)) .S))
    (TwinFamilies.nf_SA (TwinFamilies.nf_SAB (TwinFamilies.nf_SA TwinFamilies.nf_S) TwinFamilies.nf_S)) .S
    TwinFamilies.nf_S

/-- **τ² satisfies Lemma P*'s hypotheses** [kernel] (from `tt`). -/
theorem pside₂ : TwinPStar.PSide τ₂ := tt.s₂.pside

theorem kfree₁ : KFree τ₁ := tt.s₁.kfree

/-- the M value of τ² is 4 [kernel]. -/
theorem mv₂ : TwinPPA.mv (ofT τ₂) = 4 := by decide +kernel
'''


def term_block(c):
    nm = c['name']
    t = R5.parse(c['term'])
    if c['tf_capped']:
        tf = 'twin-freeness only capped (TF₁ / TF₂ at 20,000 reducts) [measured, capped; R79 review n4]'
    else:
        tf = 'twin-free (TF₁ / TF₂ exhaustive) [checked in Python, R78]'
    return ['-- ### `%s` = `%s` (R79 certificate `%s`, L = %d, K = %d; %d transitions, %d redex matches)'
            % (nm, abbrev(t), c['source'], c['L'], c['K'], len(c['trans']), c['matches']),
            '/-- `%s` = `%s` (%d leaves). H-rejected and one-hole [kernel]; ¬H₁ at side 1 [checked in Python, R78 '
            'review m1]; %s. -/' % (nm, c['term'], R5.size(t), tf),
            'def %s : Tm := %s\n' % (nm, D.lean_dot(t)),
            'def C0_%s : GT Nat := %s\n' % (nm, A.gt_lit(t)),
            'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, nm),
            '/-- `%s` is a one-`Y` (one-hole) term [kernel]. -/' % nm,
            'theorem %s_oneY : TwinGK.oneYP %s = true := by decide +kernel\n' % (nm, nm),
            '/-- `%s` is H-rejected [kernel]. -/' % nm,
            'theorem %s_rej : CertAut.Hacc (TwinEQ.toCtx C0_%s) = false := by decide +kernel\n' % (nm, nm)]


def cert_block(c):
    nm = tag = c['name']
    n = c['nstates']; T_ = '(TwinPPA.tlit T2_%s)' % tag; O_ = '(at2 [] O_%s)' % tag
    tl, T = A.emit_tab(tag, c, None, 'one-sided for H₂: on `C[τ¹]`, forbids `τ²`; tac L = %d, K = %d'
                       % (c['L'], c['K']))
    L = list(tl)
    parts = A.close_parts(c, T)
    L += ['theorem n_%s : 2 ≤ %d := by decide\n' % (tag, n),
          '/-- the adjacency lists are the table rows, targets are states [kernel]. -/',
          'theorem out_%s : TwinPPA.outOK %d T2_%s %s = true := by decide +kernel\n' % (tag, n, tag, O_),
          '/-- (M) for the pure filling `C[τ¹]` [kernel]. -/',
          'theorem mem_%s : (TwinPPA.runsT %s (sub (ofT τ₁) (toY C0_%s))).contains %d = true := by decide +kernel\n'
          % (tag, T_, nm, c['root'])]
    if len(parts) == 1:
        L += ['/-- (C), %d redex matches [kernel]. -/' % parts[0][2],
              'theorem closed_%s : TwinPPA.closedT %s %s (List.range %d) = true := by decide +kernel\n'
              % (tag, T_, O_, n)]
    else:
        L += ['theorem range_%s : List.range %d = %s := by decide +kernel\n'
              % (tag, n, ' ++ '.join('List.range\' %d %d' % e[:2] for e in parts))]
        for j, (s0, k, wk) in enumerate(parts):
            L += ['/-- (C) for the first argument states %d–%d, %d redex matches [kernel]. -/' % (s0, s0 + k - 1, wk),
                  'theorem cl%d_%s : TwinPPA.closedT %s %s (List.range\' %d %d) = true := by decide +kernel\n'
                  % (j, tag, T_, O_, s0, k)]
        L += ['/-- (C) [kernel]. -/',
              'theorem closed_%s : TwinPPA.closedT %s %s (List.range %d) = true := by' % (tag, T_, O_, n),
              '  rw [range_%s]' % tag,
              '  simp only [TwinPPA.closedT_append, %s, Bool.and_self]\n'
              % ', '.join('cl%d_%s' % (j, tag) for j in range(len(parts)))]
    L += ['/-- no run state of `τ²` is an argument [kernel]. -/',
          'theorem arg_%s : TwinPPA.argFreeT %d %s (ofT τ₂) = true := by decide +kernel\n' % (tag, n, T_),
          '/-- the root is not a run state of `τ²` [kernel]. -/',
          'theorem root_%s : (TwinPPA.runsT %s (ofT τ₂)).contains %d = false := by decide +kernel\n'
          % (tag, T_, c['root']),
          '/-- **vacuity** [kernel]: τ² has no run state in this automaton (that it then occurs in no reduct of `C[τ¹]`\n'
          'is the compositionality argument of the R79 review §2 [paper]; `sep_%s` does not use it). -/' % tag,
          'theorem vac_%s : TwinPPA.runsT %s (ofT τ₂) = [] := by decide +kernel\n' % (tag, T_),
          '/-- the one-sided check [kernel]. -/',
          'theorem one_%s : TwinPStar.oneOK %d T2_%s %s %d C0_%s τ₂ τ₁ = true :=' % (tag, n, tag, O_, c['root'], nm),
          '  TwinPStar.oneOK_intro out_%s mem_%s closed_%s arg_%s root_%s\n' % (tag, tag, tag, tag, tag),
          '/-- **H₂ holds at `%s`** [kernel]: no reduct of the pure `C[τ¹]` shows τ² unapplied. -/' % nm,
          'theorem h2_%s : TwinPStar.H₁ C0_%s τ₂ τ₁ := TwinPStar.h1_of_oneOK n_%s kfree₁ one_%s\n' % (tag, nm, tag, tag),
          '/-- **`%s` separates the Θ twins** [kernel]: the two fillings are not joinable (H₂ + Theorem A*). -/' % nm,
          'theorem sep_%s : ¬ Joinable (fill (TwinEQ.toCtx C0_%s) τ₁) (fill (TwinEQ.toCtx C0_%s) τ₂) :=' % (tag, nm, nm),
          '  TwinPStar.not_joinable_of_oneOK₂ pside₂ kfree₁ %s_rej n_%s one_%s\n' % (nm, tag, tag),
          '/-- the separation on `C45.back %s` [kernel]. -/' % nm,
          'theorem sepB_%s : ¬ Joinable (fill (C45.back %s) τ₁) (fill (C45.back %s) τ₂) := by' % (tag, nm, nm),
          '  rw [← ctx_%s]' % nm,
          '  exact sep_%s\n' % tag]
    return L


def emit_controls(certs):
    k0 = certs[0]
    ca, qt = ctl_arg(k0)
    cd, i = ctl_drop(k0)
    L = ['-- ## Controls: the check rejects wrong or mutated certificates\n',
         '/-- **control** [kernel]: the `k0` table read as an H₁ certificate (on `C[τ²]`, forbidding τ¹) is rejected. It\n'
         'fails at (M) — the pure `C[τ²]` does not run into this table\'s root — as any certificate does on the other\n'
         'filling, so it is a weak control and says nothing about H₁ itself (R79 review n4). -/',
         'theorem ctl_k0_H1 : TwinPStar.oneOK %d T2_k0 (at2 [] O_k0) %d C0_k0 τ₁ τ₂ = false := by decide +kernel\n'
         % (k0['nstates'], k0['root'])]
    doc_a = ('the `k0` table plus τ²\'s subterm automaton on fresh states (%d–%d) and the transition `(0, %d, %d)`: '
             'τ² has the run state %d, used as an argument' % (k0['nstates'], ca['nstates'] - 1, qt, ca['root'], qt))
    L += A.emit_tab('ctl_arg', ca, None, doc_a)[0]
    L += ['/-- **(A) fails** [kernel]: %s. -/' % doc_a,
          'theorem ctl_arg_argFree : TwinPPA.argFreeT %d (TwinPPA.tlit T2_ctl_arg) (ofT τ₂) = false := by decide +kernel\n'
          % ca['nstates'],
          '/-- **rejected** [kernel]. -/',
          'theorem ctl_arg_rejected : TwinPStar.oneOK %d T2_ctl_arg (at2 [] O_ctl_arg) %d C0_k0 τ₂ τ₁ = false := by '
          'decide +kernel\n' % (ca['nstates'], ca['root'])]
    doc_d = 'the `k0` table with transition #%d `%s` dropped: (M) or (C) fails' % (i, tuple(k0['trans'][i]))
    L += A.emit_tab('ctl_drop', cd, None, doc_d)[0]
    L += ['/-- **rejected** [kernel]: %s. -/' % doc_d,
          'theorem ctl_drop_rejected : TwinPStar.oneOK %d T2_ctl_drop (at2 [] O_ctl_drop) %d C0_k0 τ₂ τ₁ = false := by '
          'decide +kernel\n' % (cd['nstates'], cd['root'])]
    return L


def build(fx):
    certs = [O.unflat(e) for e in fx['certs']]
    L = [HEAD % (R5.show(T1), R5.show(T2), D.lean_dot(T1), D.lean_dot(T2))]
    for c in certs:
        L += term_block(c) + cert_block(c)
    names = [c['name'] for c in certs]
    L += ['/-- **all 13 H₁-failing contexts at Θ(S (S (S S) S), S) are separated** [kernel] (H₂ + Theorem A*). -/',
          'theorem sep_all : %s :=' % ' ∧\n    '.join(
              '¬ Joinable (fill (TwinEQ.toCtx C0_%s) τ₁) (fill (TwinEQ.toCtx C0_%s) τ₂)' % (n, n) for n in names),
          '  ⟨%s⟩\n' % ', '.join('sep_%s' % n for n in names)]
    L += emit_controls(certs)
    L += ['end TwinH2Theta\n']
    return {OUT: '\n'.join(L)}


def run_checks(fx):
    res = {}
    certs = [O.unflat(e) for e in fx['certs']]
    for c in certs:
        r = check(c)
        r['ok'] = r['ok'] and r['runs_tau'] == 0 and r['matches'] == c['matches']
        res[c['name']] = r
    ca, _ = ctl_arg(certs[0])
    r = check(ca)
    res['ctl_arg'] = {'ok': not r['ok'] and not r['A']}
    res['ctl_drop'] = {'ok': not check(ctl_drop(certs[0])[0])['ok']}
    return res


def main(argv):
    if len(argv) < 2 or argv[1] not in ('emit', 'check', 'fixture'): print(USAGE); return 2
    if argv[1] == 'fixture':
        fx = build_fixture()
        json.dump(fx, open(FIXTURE, 'w'), separators=(',', ':'))
        print('wrote', os.path.relpath(FIXTURE, D.ROOT), len(fx['certs']), 'certs')
        return 0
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
