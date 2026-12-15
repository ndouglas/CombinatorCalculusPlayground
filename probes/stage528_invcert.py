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
EXTRA = ['t2', 't3']     # larger K = 3 certificates, grouped transitions (`TwinInv.closedOKG`), one file each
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


def lean_groups(trans, nstates, per=10):
    G = [[] for _ in range(nstates)]
    for q1, q2, q in trans: G[q1].append((q2, q))
    rows = ['[' + ', '.join('(%d, %d)' % e for e in g) + ']' for g in G]
    return '[\n  ' + ',\n  '.join(rows) + ']', G


def grouped_block(nm, c):
    t = R5.parse(c['term'])
    gl, G = lean_groups(c['trans'], c['nstates'])
    # the flattening is the fixture's transition list up to order
    assert sorted((i, a, b) for i, g in enumerate(G) for a, b in g) == sorted(map(tuple, c['trans']))
    d = 'TwinInv.flatFrom 0 G_%s' % nm
    L = ['/-- `%s` = `%s` (%d leaves). -/' % (nm, c['term'], R5.size(t)),
         'def %s : Tm := %s\n' % (nm, R5.lean_tm(t)),
         '/-- the transitions of `𝒜_%s` grouped by source state (%d states, %d transitions, K = %d; Stage 527 '
         '`cert_%s_K%d.json`). -/' % (nm, c['nstates'], len(c['trans']), c['K'], nm, c['K']),
         'def G_%s : List (List (Nat × Nat)) := %s\n' % (nm, gl),
         'def root_%s : Nat := %d\n' % (nm, c['root']),
         'theorem %s_mem : memOK (%s) root_%s %s = true := by decide +kernel\n' % (nm, d, nm, nm),
         'theorem %s_closed : TwinInv.closedOKG G_%s = true := by decide +kernel\n' % (nm, nm)]
    for sg in GOOD:
        V = values(c['trans'], c['nstates'], sg)
        L += ['def V_%s_%d : List (List Val) := %s\n' % (nm, sg, lean_tab(V)),
              'theorem %s_vals_%d : valsOK %d (%s) V_%s_%d root_%s = true := by decide +kernel\n'
              % (nm, sg, sg, d, nm, sg, nm)]
    L += ['theorem %s_vals : ∀ σ ∈ TwinGK.good, ∃ V, valsOK σ (%s) V root_%s = true := by' % (nm, d, nm),
          '  intro σ hσ',
          '  simp only [TwinGK.good, List.mem_cons, List.not_mem_nil, or_false] at hσ',
          '  rcases hσ with ' + ' | '.join(['rfl'] * len(GOOD)),
          '\n'.join('  · exact ⟨_, %s_vals_%d⟩' % (nm, sg) for sg in GOOD) + '\n',
          '/-- `%s` is an H-rejected one-`Y` term with %d leaves and `mval` 5 [kernel]. -/' % (nm, R5.size(t)),
          'theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false ∧ TwinGK.leavesT %s = %d ∧'
          % (nm, nm, nm, nm, R5.size(t)),
          '    CertAut.mval (C45.back %s) = 5 := by decide +kernel\n' % nm,
          '/-- **no reduct of `%s` has a route at any good state** [kernel] (C70 at `%s`). -/' % (nm, nm),
          'theorem %s_noRoute : ∀ σ ∈ TwinGK.good, ∀ D, C45.GT.Steps %s D → ∀ β, TwinGK.routeOK σ D β = false :='
          % (nm, nm),
          '  TwinInv.noRoute_of_grouped %s_mem %s_closed %s_vals\n' % (nm, nm, nm),
          '/-- **`%s` has no flat certificate at any good state** [kernel] (¬C61 at `%s`). -/' % (nm, nm),
          'theorem %s_noCert : ∀ σ ∈ TwinGK.good, ∀ ps β, TwinRoute.certOK σ %s ps β = false :=' % (nm, nm),
          '  TwinInv.noCert_of_grouped %s_mem %s_closed %s_vals\n' % (nm, nm, nm)]
    return L


C61_BLOCK = '''/-- **C70** [kernel] (R67 §1, Stage 528): no S-reduct of t₁ = `S S S (S y) P₁` carries a route at any of the nine
good states. -/
theorem c70 : ∀ σ ∈ TwinGK.good, ∀ D, C45.GT.Steps t1 D → ∀ β, TwinGK.routeOK σ D β = false := t1_noRoute

/-- **C61 is false** [kernel] (R67 §1.5; R65 (1a) as stated): t₁ is an H-rejected one-`Y` term without a flat
certificate at any good state (`C61_iff`: `TwinInv.C61` is R65 (1a) as stated). -/
theorem c61_false : ¬ TwinInv.C61 :=
  TwinInv.not_C61_of_invOK t1_rej.1 t1_rej.2.1 t1_invOK

/-- `TwinInv.C61` is literally R65 (1a): every H-rejected one-`Y` term has a flat certificate at every good state. -/
theorem C61_iff : TwinInv.C61 ↔ (∀ t : Tm, TwinGK.oneYP t = true → CertAut.Hacc (C45.back t) = false →
    ∀ σ ∈ TwinGK.good, ∃ ps β, TwinRoute.certOK σ t ps β = true) := Iff.rfl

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


# ---------------- separation after C61's failure (R67 §4.2): Lemma E + Gross–Knuth heterogeneous routes ----------
# Terms over S and constants: 'S', an int i (the constant c i), or a pair (f, x).
LEAN_PAIR = {'P1': ('twin₁', 'twin₂', 'C43P.tp_P1', 'SpineHole.cls_P1', 'TwinElim.Ex.P1_rhSuf'),
             'P2': ('twinP2₁', 'twinP2₂', 'C43P.tp_P2', 'SpineHole.cls_P2', None),
             'P3': ('twinP3₁', 'twinP3₂', 'C43P.tp_P3', 'SpineHole.cls_P3', None),
             'P4': ('twinP4₁', 'twinP4₂', 'C43P.tp_P4', 'SpineHole.cls_P4', None)}


def to_c(t, y=0):
    if t == 'S': return 'S'
    if t == 'y': return y
    return (to_c(t[0], y), to_c(t[1], y))


def dev(t):
    """C45.GT.dev, literally."""
    if isinstance(t, tuple):
        f, x = t
        if isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == 'S':
            dx = dev(x)
            return ((dev(f[0][1]), dx), (dev(f[1]), dx))
        return (dev(f), dev(x))
    return t


def devk(t, k):
    for _ in range(k): t = dev(t)
    return t


def occurrences(t, path=()):
    if isinstance(t, int): return [path]
    if t == 'S': return []
    return occurrences(t[0], path + (0,)) + occurrences(t[1], path + (1,))


def put(t, path, v):
    if not path: return v
    return (put(t[0], path[1:], v), t[1]) if path[0] == 0 else (t[0], put(t[1], path[1:], v))


def labelled(u):
    """applied occurrences -> c 2, the first other occurrence -> c 0 (final), the rest -> c 1."""
    occ = occurrences(u)
    ap = [p for p in occ if p and p[-1] == 0]
    rest = [p for p in occ if p not in ap]
    L = u
    for p in ap: L = put(L, p, 2)
    for i, p in enumerate(rest): L = put(L, p, 0 if i == 0 else 1)
    return L, len(ap), len(rest)


def erase(t):
    if isinstance(t, int): return 0
    if t == 'S': return t
    return (erase(t[0]), erase(t[1]))


def subst2(x, t):
    if isinstance(t, int): return x if t == 2 else t
    if t == 'S': return t
    return (subst2(x, t[0]), subst2(x, t[1]))


def applied_ge1(t, j, n=0):
    """TwinElim.appliedGE j 1."""
    if isinstance(t, int): return t != j or n >= 1
    if t == 'S': return True
    return applied_ge1(t[0], j, n + 1) and applied_ge1(t[1], j, 0)


class HReading:
    """TwinRouteH's reading with every constant at state sg (structural tokens; node tokens not needed here)."""
    def __init__(self, sg):
        self.sg = sg; self.m = {}

    def st(self, t):
        if t == 'S': return 0
        if isinstance(t, int): return self.sg
        k = id(t); r = self.m.get(k)
        if r is None: r = self.m[k] = R5.d(self.st(t[0]), self.st(t[1]))
        return r

    def tok(self, k, t):
        if not isinstance(t, tuple): return None
        f, x = t
        if k == 'sc': return x if f == 'S' else None
        if k in ('s1', 's2'):
            if isinstance(f, tuple) and f[0] == 'S': return f[1] if k == 's1' else x
            return None
        if k in ('nf', 'na'):
            if self.st(f) == 34: return f if k == 'nf' else x
            return None
        raise ValueError(k)

    def extract(self, beta, t):
        for k in beta:
            t = self.tok(k, t)
            if t is None: return None
        return t


def spineC(t):
    while isinstance(t, tuple): t = t[1]
    return t if isinstance(t, int) else None


def gk_route_ok(t, k, sg, beta):
    D = devk(t, k)
    E = HReading(sg).extract(beta, D)
    return E is not None and spineC(E) == 0


def sep_data(fx, e):
    c = fx['certs'][e['t']]
    C0 = to_c(R5.parse(c['term']))
    u = devk(C0, e['k0'])
    L, nap, nrest = labelled(u)
    tau1, tau2, sg = fx['pairs'][e['pair']]
    x2 = to_c(R5.parse(tau2))
    return C0, L, nap, nrest, x2, sg


def check_sep(fx, e):
    C0, L, nap, nrest, x2, sg = sep_data(fx, e)
    v = subst2(x2, L)
    return {'ok': (nap == 1 and nrest == 2 and erase(L) == devk(C0, e['k0']) and applied_ge1(L, 2)
                   and gk_route_ok(v, e['k'], sg, e['beta'])),
            'neg_tok': not gk_route_ok(v, e['k'], sg, e['beta'][:-1]),
            'size': csize(devk(v, e['k']))}


def csize(t):
    return csize(t[0]) + csize(t[1]) if isinstance(t, tuple) else 1


def lean_c(t):
    if t == 'S': return 's'
    if isinstance(t, int): return 'y%d' % t
    return 'a %s %s' % (_pc(t[0]), _pc(t[1]))


def _pc(t):
    return lean_c(t) if not isinstance(t, tuple) else '(' + lean_c(t) + ')'


SEP_HEAD = """-- generated by probes/stage528_invcert.py emit; do not edit by hand
--! # Stage 528: t₁ and t₂ separated for P1–P4 after C61's failure (R67 §4.2, review m4)
-- Lemma E elimination of the applied occurrence (`c 2`) by the side-2 filler, then a heterogeneous route on a
-- Gross–Knuth iterate ending in the final occurrence (`c 0`; the other occurrence `c 1` inert); `TwinInvSep.sep_of_elim`.
-- Data: fixture `probes/stage528_invcert_fixture.json` (`sep`, Stage 527's `sepcert.py` routes).
import CombinatorCalculusPlayground.Universality.TwinInvariantSep
import CombinatorCalculusPlayground.Universality.TwinInvariantCerts

set_option Elab.async false

namespace TwinInvSepCerts

open C45 (GT Tm)
open TwinInvSep (gkCertOKH erase subst2 sep_of_elim)
open TwinElim.Lit

/-- the constant `c 2` (the eliminated, applied occurrence). -/
abbrev y2 : GT Nat := .c 2

/-- `t₂ = S (S (S (S (S S S (S y))))) (S (S S)) (S S)` (R67), as a `Tm`. -/
def t2 : Tm := %s

/-- t₂ is an H-rejected one-`Y` term with 14 leaves and `mval` 5 [kernel]. C61 fails there too [kernel]: its invariant
certificate is `TwinInvCerts.t2_noCert` (`TwinInvariantCertsT2.lean`, not imported here to keep this file light; the two
definitions of t₂ are equal by `rfl`, `Audit.lean`). -/
theorem t2_rej : TwinGK.oneYP t2 = true ∧ CertAut.Hacc (C45.back t2) = false ∧ TwinGK.leavesT t2 = 14 ∧
    CertAut.mval (C45.back t2) = 5 := by decide +kernel
"""


def lean_dot(t):
    """a `Tm` literal with constructor dot-notation (no literal namespace needed)."""
    if t == 'S': return '.S'
    if t == 'y': return '.c true'
    return '.app (%s) (%s)' % (lean_dot(t[0]), lean_dot(t[1]))


def build_sep(fx):
    L = [SEP_HEAD % lean_dot(R5.parse(fx['certs']['t2']['term']))]
    for nm, tm in (('t1', 'TwinInvCerts.t1'), ('t2', 't2')):
        c = fx['certs'][nm]
        C0 = to_c(R5.parse(c['term']))
        es = [e for e in fx['sep'] if e['t'] == nm]
        k0 = es[0]['k0']
        Lb = labelled(devk(C0, k0))[0]
        L += ['/-- `%s` with the hole as `c 0`. -/' % nm, 'def C0_%s : GT Nat := %s\n' % (nm, lean_c(C0)),
              'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, tm),
              '/-- `dev^[%d] C0_%s` labelled: the applied occurrence `c 2`, the final `c 0`, the other `c 1`. -/'
              % (k0, nm),
              'def L_%s : GT Nat := %s\n' % (nm, lean_c(Lb)),
              'theorem L_%s_ok : erase L_%s = C45.GT.dev^[%d] C0_%s ∧ TwinElim.appliedGE 2 1 L_%s = true := by'
              % (nm, nm, k0, nm, nm),
              '  decide +kernel\n']
        for e in es:
            p = e['pair']; t1n, t2n, tp, cls, suf = LEAN_PAIR[p]
            x2 = to_c(R5.parse(fx['pairs'][p][1])); sg = fx['pairs'][p][2]
            beta = ', '.join('.' + b for b in e['beta'])
            nmx = '%s_%s' % (nm, p)
            hsuf = suf or 'TwinFinalHit.rhSuf_of_rh_eq %s.ne (%s.1.trans %s.2.1.symm)' % (tp, cls, cls)
            L += ['/-- the embedding of `%s`. -/' % t2n,
                  'theorem emb_%s : TwinKappa.emb %s = some (%s) := by decide\n' % (nmx, t2n, lean_c(x2)),
                  '/-- the route at σ = %d on Gross–Knuth iterate %d of the eliminated context. -/' % (sg, e['k']),
                  'theorem cert_%s : gkCertOKH (fun _ => %d) 0 (subst2 (%s) L_%s) %d [%s] = true := by decide +kernel\n'
                  % (nmx, sg, lean_c(x2), nm, e['k'], beta),
                  '/-- negative control: without its last token the route does not end in `c 0`. -/',
                  'example : gkCertOKH (fun _ => %d) 0 (subst2 (%s) L_%s) %d [%s] = false := by decide +kernel\n'
                  % (sg, lean_c(x2), nm, e['k'], ', '.join('.' + b for b in e['beta'][:-1])),
                  '/-- **%s separated for %s** [kernel] (R67 §4.2): the twin fillings of the H-rejected context `back %s`, '
                  'which has no flat certificate (C61 fails), are not joinable. -/' % (nm, p, nm),
                  'theorem sep_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s) := by'
                  % (nmx, tm, t1n, tm, t2n),
                  '  rw [← ctx_%s]' % nm,
                  '  exact sep_of_elim %s %s.2.2.1 %s.2.2.2 (%s) L_%s_ok.1 L_%s_ok.2 emb_%s cert_%s\n'
                  % (tp, cls, cls, hsuf, nm, nm, nmx, nmx)]
    L.append('end TwinInvSepCerts\n')
    return '\n'.join(L)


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
        L.append('-- the %d-group literal of %s needs more than the default recursion depth of the list-literal '
                 'elaborator.\nset_option maxRecDepth 20000\n' % (c['nstates'], nm))
        L += grouped_block(nm, c)
        L.append('end TwinInvCerts\n')
        files[os.path.join(U, 'TwinInvariantCerts%s.lean' % nm.upper())] = '\n'.join(L)
    files[os.path.join(U, 'TwinInvariantSepCerts.lean')] = build_sep(fx)
    return files


def run_checks(fx):
    return {nm: check_cert(fx['certs'][nm]) for nm in ['t1', 't2', 't3']}


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check'): print(USAGE); return 2
    fx = load_fixture()
    res = run_checks(fx)
    for e in fx['sep']:
        res['sep_%s_%s' % (e['t'], e['pair'])] = r = check_sep(fx, e)
        r['ok'] = r['ok'] and r['neg_tok']
    for k, r in res.items(): print(k, r, flush=True)
    if not all(r['ok'] for r in res.values()): return 1
    if argv[1] == 'emit':
        for path, text in build(fx).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT), len(text.encode()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
