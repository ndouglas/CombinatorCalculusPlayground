# Stage 528: tree-automaton invariant certificates (R67 §1.1–§1.3, §1.6) pinned in the kernel, a Python checker, and the
# emitter of the decide-checked Lean data `CombinatorCalculusPlayground/Universality/TwinInvariantCerts*.lean` (checked
# there by `TwinInv.memOK` / `closedOK` / `valsOK`, `decide +kernel`; soundness `TwinInv.noCert_of_invOK`,
# `TwinInv.noRoute_of_invOK`, `TwinInv.not_C61_of_invOK`).
#
# A certificate is a nondeterministic bottom-up tree automaton over {S, y, app}: leaf S -> state 0, leaf y -> state 1,
# transitions (q1, q2, q) for app(q1, q2) -> q, a root state. Checks (as in the kernel):
#   (M) memOK     — the term has a run into the root (subset run);
#   (C) closedOK  — every redex match (0, qa, r1), (r1, qb, r2), (r2, qc, q) has p1 in δ(qa, qc), p2 in δ(qb, qc) with
#                   (p1, p2, q) in δ (the same qc for both copies of the duplicated argument);
#   (N) valsOK σ  — a table V of reading values per state (`TwinInv.Val`: st, ye, an, R, AR, hd, Ra; the least
#                   fixpoint, computed here and emitted, so the kernel only checks a post-fixed point) with vS in V(0),
#                   vC σ in V(1), closure under vApp along δ, and no root value with R.
# `Val` / `vApp` here are the Lean definitions literally (`TwinInv.vS`, `vC`, `rApp`, `vApp`); the tests cross-validate
# the R component against the exact route search of Stage 525 (`stage525_gkcerts.Reading.R`) on random terms.
# Data: the committed fixture probes/stage528_invcert_fixture.json (Stage 527's certificates, provenance inside).
# CLI:  python3 probes/stage528_invcert.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage528_invcert.py check    (re-checks only; exit 1 on a failure)
import json, os, sys

import stage517_routecert as R5

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
GOOD = R5.GOOD
FIXTURE = os.path.join(HERE, 'stage528_invcert_fixture.json')
PINNED = ['t1']          # certificates pinned in the kernel (t2, t3: see EXTRA)
EXTRA = []               # t2, t3: larger K = 3 certificates (checked here; not pinned, see run_checks)
USAGE = 'usage: stage528_invcert.py emit|check'


def load_fixture():
    return json.load(open(FIXTURE))


# ---------------- values (TwinInv.Val, literally) ----------------
# Val = (st, ye, an, R, AR, hd, Ra); hd: 0 = S, 1 = S a, 2 = constant, 3 = other
VS = (0, False, True, False, False, 0, False)


def vC(sg):
    return (sg, True, True, True, True, 2, False)


def headOkV(v):
    return v[5] == 0 or v[5] == 1 or (v[5] == 3 and v[0] == 34)


def rApp(f, x):
    return (x[1] or (f[0] == 34 and (f[3] or x[3])) or (f[5] == 0 and x[3]) or (f[5] == 1 and (f[6] or x[3]))
            or x[4])


def vApp(f, x):
    an = headOkV(f) and x[2]
    r = rApp(f, x)
    return (R5.d(f[0], x[0]), x[1], an, r, (an and r) or x[4], 1 if f[5] == 0 else 3, f[5] == 0 and x[3])


def valOf(t, sg):
    if t == 'S': return VS
    if t == 'y': return vC(sg)
    return vApp(valOf(t[0], sg), valOf(t[1], sg))


# ---------------- the three checks ----------------
def index(trans):
    out = {}
    for q1, q2, q in trans: out.setdefault((q1, q2), set()).add(q)
    return out


def run_states(out, t):
    if t == 'S': return {0}
    if t == 'y': return {1}
    A = run_states(out, t[0]); B = run_states(out, t[1]); r = set()
    for a in A:
        for b in B: r |= out.get((a, b), set())
    return r


def closure(trans):
    """(matches, failures) of the closure check."""
    out = index(trans); left = {}
    for (q1, q2) in out: left.setdefault(q1, set()).add(q2)
    n = 0; fails = []
    for qa in sorted(left.get(0, ())):
        for r1 in sorted(out[(0, qa)]):
            for qb in sorted(left.get(r1, ())):
                for r2 in sorted(out[(r1, qb)]):
                    for qc in sorted(left.get(r2, ())):
                        for q in sorted(out[(r2, qc)]):
                            n += 1
                            if not any(q in out.get((p1, p2), ()) for p1 in out.get((qa, qc), ())
                                       for p2 in out.get((qb, qc), ())):
                                fails.append((qa, qb, qc, q))
    return n, fails


def values(trans, nstates, sg):
    """least fixpoint of the value sets; a list (by state) of sorted value lists."""
    V = [set() for _ in range(nstates)]
    V[0].add(VS); V[1].add(vC(sg))
    ch = True
    while ch:
        ch = False
        for a, b, q in trans:
            for u in list(V[a]):
                for w in list(V[b]):
                    v = vApp(u, w)
                    if v not in V[q]: V[q].add(v); ch = True
    return [sorted(s) for s in V]


def check_cert(c):
    t = R5.parse(c['term'])
    res = {'mem': c['root'] in run_states(index(c['trans']), t)}
    n, fails = closure(c['trans'])
    res['matches'] = n; res['closure_failures'] = len(fails)
    res['rootR'] = {}
    for sg in GOOD:
        V = values(c['trans'], c['nstates'], sg)
        res['rootR'][sg] = sum(1 for v in V[c['root']] if v[3])
    res['ok'] = res['mem'] and not fails and all(x == 0 for x in res['rootR'].values())
    return res


# ---------------- Lean emission ----------------
def lb(b):
    return 'true' if b else 'false'


def lean_val(v):
    return '⟨%d, %s, %s, %s, %s, %d, %s⟩' % (v[0], lb(v[1]), lb(v[2]), lb(v[3]), lb(v[4]), v[5], lb(v[6]))


def lean_trans(trans, per=12):
    rows = [', '.join('(%d, %d, %d)' % tuple(e) for e in trans[i:i + per]) for i in range(0, len(trans), per)]
    return '[\n  ' + ',\n  '.join(rows) + ']'


def lean_tab(V):
    return '[\n  ' + ',\n  '.join('[' + ', '.join(lean_val(v) for v in s) + ']' for s in V) + ']'


HEAD = '''-- generated by probes/stage528_invcert.py emit; do not edit by hand
--! # Stage 528: %s
%s
import CombinatorCalculusPlayground.Universality.TwinInvariant

set_option Elab.async false

namespace TwinInvCerts

open C45 (Tm)
open TwinInv (Trans Val InvCert memOK closedOK valsOK invOK)
open TwinRoute.Lit
'''


def cert_block(nm, c):
    t = R5.parse(c['term'])
    L = ['/-- `%s` = `%s` (%d leaves). -/' % (nm, c['term'], R5.size(t)),
         'def %s : Tm := %s\n' % (nm, R5.lean_tm(t)),
         '/-- the transitions of `𝒜_%s` (%d states, %d transitions, K = %d; Stage 527 `cert_%s_K%d.json`). -/'
         % (nm, c['nstates'], len(c['trans']), c['K'], nm, c['K']),
         'def δ_%s : Trans := %s\n' % (nm, lean_trans(c['trans'])),
         '/-- the root state of `𝒜_%s`. -/' % nm,
         'def root_%s : Nat := %d\n' % (nm, c['root'])]
    for sg in GOOD:
        V = values(c['trans'], c['nstates'], sg)
        L += ['/-- the least value table of `𝒜_%s` at σ = %d (%d values). -/' % (nm, sg, sum(map(len, V))),
              'def V_%s_%d : List (List Val) := %s\n' % (nm, sg, lean_tab(V))]
    L += ['/-- `𝒜_%s` with its nine value tables. -/' % nm,
          'def A_%s : InvCert := ⟨δ_%s, root_%s, [%s]⟩\n' % (nm, nm, nm,
                                                          ', '.join('(%d, V_%s_%d)' % (sg, nm, sg) for sg in GOOD)),
          '/-- (M) `%s` has a run into the root [kernel]. -/' % nm,
          'theorem %s_mem : memOK δ_%s root_%s %s = true := by decide +kernel\n' % (nm, nm, nm, nm),
          '/-- (C) every language of `𝒜_%s` is closed under S-steps [kernel]. -/' % nm,
          'theorem %s_closed : closedOK δ_%s = true := by decide +kernel\n' % (nm, nm)]
    for sg in GOOD:
        L += ['theorem %s_vals_%d : valsOK %d δ_%s V_%s_%d root_%s = true := by decide +kernel\n'
              % (nm, sg, sg, nm, nm, sg, nm)]
    L += ['/-- all three checks at all nine good states [kernel]. -/',
          'theorem %s_invOK : invOK A_%s %s = true :=' % (nm, nm, nm),
          '  TwinInv.invOK_intro %s_mem %s_closed rfl (by' % (nm, nm),
          '    simp only [A_%s, List.all_cons, List.all_nil, %s, Bool.and_true])\n'
          % (nm, ', '.join('%s_vals_%d' % (nm, sg) for sg in GOOD)),
          '/-- `%s` is an H-rejected one-`Y` term with %d leaves and `mval` 5 [kernel]. -/' % (nm, R5.size(t)),
          'theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false ∧ TwinGK.leavesT %s = %d ∧'
          % (nm, nm, nm, nm, R5.size(t)),
          '    CertAut.mval (C45.back %s) = 5 := by decide +kernel\n' % nm,
          '/-- **no reduct of `%s` has a route at any good state** [kernel] (C70 at `%s`). -/' % (nm, nm),
          'theorem %s_noRoute : ∀ σ ∈ TwinGK.good, ∀ D, C45.GT.Steps %s D → ∀ β, TwinGK.routeOK σ D β = false :='
          % (nm, nm),
          '  TwinInv.noRoute_of_invOK %s_invOK\n' % nm,
          '/-- **`%s` has no flat certificate at any good state** [kernel] (¬C61 at `%s`). -/' % (nm, nm),
          'theorem %s_noCert : ∀ σ ∈ TwinGK.good, ∀ ps β, TwinRoute.certOK σ %s ps β = false :=' % (nm, nm),
          '  TwinInv.noCert_of_invOK %s_invOK\n' % nm]
    return L


C61_BLOCK = '''/-- **C70** [kernel] (R67 §1, Stage 528): no S-reduct of t₁ = `S S S (S y) P₁` carries a route at any of the nine
good states. -/
theorem c70 : ∀ σ ∈ TwinGK.good, ∀ D, C45.GT.Steps t1 D → ∀ β, TwinGK.routeOK σ D β = false := t1_noRoute

/-- **C61 is false** [kernel] (R67 §1.5; R65 (1a) as stated): t₁ is an H-rejected one-`Y` term without a flat
certificate at any good state. -/
theorem c61_false : ¬ (∀ t : Tm, TwinGK.oneYP t = true → CertAut.Hacc (C45.back t) = false →
    ∀ σ ∈ TwinGK.good, ∃ ps β, TwinRoute.certOK σ t ps β = true) :=
  TwinInv.not_C61_of_invOK t1_rej.1 t1_rej.2.1 t1_invOK

-- ## Negative controls: the checks are live

/-- the certificate is not vacuous: dropping the transition `%s` breaks (M), dropping `%s` breaks (C). -/
example : memOK (δ_t1.erase %s) root_t1 t1 = false := by decide +kernel
example : closedOK (δ_t1.erase %s) = false := by decide +kernel

/-- (N) is live: at state %d (a route-carrying language) the value table has a value with `R`, so `valsOK` with that
state as the root fails. -/
example : valsOK 22 δ_t1 V_t1_22 %d = false := by decide +kernel

/-- a term with a route (`S S S (S y) (S S S S)`, C67) is not accepted at the root. -/
example : memOK δ_t1 root_t1 TwinGK.C67.t = false := by decide +kernel
'''


def negatives(c):
    """a transition whose removal breaks (M) only, one whose removal breaks (C) but not (M), and a state with R."""
    t = R5.parse(c['term']); tr = [tuple(e) for e in c['trans']]
    mneg = cneg = None
    for e in tr:
        rest = [x for x in tr if x != e]
        m = c['root'] in run_states(index(rest), t)
        if mneg is None and not m: mneg = e
        if cneg is None and m and closure(rest)[1]: cneg = e
        if mneg and cneg: break
    V = values(c['trans'], c['nstates'], 22)
    rst = next(q for q in range(c['nstates']) if any(v[3] for v in V[q]) and q > 1)
    return mneg, cneg, rst


def build(fx):
    files = {}
    c = fx['certs']['t1']
    mneg, cneg, rst = negatives(c)
    L = [HEAD % ('C70 and ¬C61 in the kernel — the 49-state invariant certificate 𝒜₁ for t₁ (R67 §1.3)',
                 '-- Stage 527\'s `cert_t1_K1.json` (fixture `probes/stage528_invcert_fixture.json`); the value tables are\n'
                 '-- the least fixpoints at each good state (`TwinInv.valsOK` checks a post-fixed point).')]
    L += cert_block('t1', c)
    L.append(C61_BLOCK % ('(%d, %d, %d)' % mneg, '(%d, %d, %d)' % cneg, '(%d, %d, %d)' % mneg,
                          '(%d, %d, %d)' % cneg, rst, rst))
    L.append('end TwinInvCerts\n')
    files[os.path.join(U, 'TwinInvariantCerts.lean')] = '\n'.join(L)
    for nm in EXTRA:
        c = fx['certs'][nm]
        L = [HEAD.replace('import CombinatorCalculusPlayground.Universality.TwinInvariant',
                          'import CombinatorCalculusPlayground.Universality.TwinInvariantCerts')
             % ('C70 at %s — the %d-state invariant certificate (R67 §1.5)' % (nm, c['nstates']),
                '-- Stage 527\'s `cert_%s_K3.json` (fixture `probes/stage528_invcert_fixture.json`).' % nm)]
        L += cert_block(nm, c)
        L.append('end TwinInvCerts\n')
        files[os.path.join(U, 'TwinInvariantCerts%s.lean' % nm.upper())] = '\n'.join(L)
    return files


def run_checks(fx):
    return {nm: check_cert(fx['certs'][nm]) for nm in ['t1', 't2', 't3']}


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check'): print(USAGE); return 2
    fx = load_fixture()
    res = run_checks(fx)
    for k, r in res.items(): print(k, r, flush=True)
    if not all(r['ok'] for r in res.values()): return 1
    if argv[1] == 'emit':
        for path, text in build(fx).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
