# Stage 530: deferred Lemma E elimination separations (R68 §1.1–§1.2, as reviewed) pinned in the kernel — a Python
# checker and the emitter of the decide-checked Lean files
# `CombinatorCalculusPlayground/Universality/TwinInvariantDeferCerts*.lean` (one file per member; the theorems instantiate
# `TwinInvSep.sep_of_elim_defer`).
#
# The scheme, per (member t = C[y], twin pair P):
#   1. u = dev^[k0](C0)  (C0: the hole as a constant; `C45.GT.dev`, the complete development);
#   2. label the constant occurrences of u left to right 1..m (tree occurrences), giving L* with `erase L* = u`;
#   3. E = the labels all of whose copies are function parts in dev^[n](L*)  (n = 2 for every instance);
#   4. L = L* with E -> c 2, the final label -> c 0, every other label -> c 1  (so `appliedGE 2 1 (dev^[n] L)`);
#   5. a route β on dev^[round](subst2 x2 L), every constant read at σ = st(pair) (`TwinRouteH.extractH`), ending in c 0
#      (`TwinInvSep.gkCertOKH`).
# Terms are hash-consed (class Store): 0 = S, -(j + 1) = the constant c j, positive ids = application nodes. Every function here transcribes the Lean definition named in its docstring.
# Data: the committed fixture probes/stage530_defercert_fixture.json (Stage 529's `sepcerts.jsonl`, provenance inside).
# CLI:  python3 probes/stage530_defercert.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage530_defercert.py check    (re-checks only; exit 1 on a failure)
import json, os, sys

import stage517_routecert as R5

sys.setrecursionlimit(1000000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
FIXTURE = os.path.join(HERE, 'stage530_defercert_fixture.json')
USAGE = 'usage: stage530_defercert.py emit|check'
LEAN_PAIR = {'P1': ('twin₁', 'twin₂', 'C43P.tp_P1', 'SpineHole.cls_P1', 'TwinElim.Ex.P1_rhSuf'),
             'P2': ('twinP2₁', 'twinP2₂', 'C43P.tp_P2', 'SpineHole.cls_P2', None),
             'P3': ('twinP3₁', 'twinP3₂', 'C43P.tp_P3', 'SpineHole.cls_P3', None),
             'P4': ('twinP4₁', 'twinP4₂', 'C43P.tp_P4', 'SpineHole.cls_P4', None)}


def load_fixture():
    return json.load(open(FIXTURE))


class Store:
    """hash-consed `GT Nat`: 0 = S, -(j + 1) = the constant c j, positive ids = application nodes."""

    def __init__(self):
        self.F = [None]; self.X = [None]; self.idx = {}; self.devm = {}

    @staticmethod
    def c(j):
        return -(j + 1)

    @staticmethod
    def cidx(t):
        return -t - 1

    def app(self, f, x):
        k = (f, x); r = self.idx.get(k)
        if r is None:
            r = len(self.F); self.F.append(f); self.X.append(x); self.idx[k] = r
        return r

    def of_tuple(self, t, y=0):
        """an 'S' / 'y' / (f, x) term with y read as the constant c y."""
        if t == 'S': return 0
        if t == 'y': return self.c(y)
        return self.app(self.of_tuple(t[0], y), self.of_tuple(t[1], y))

    def dev(self, t):
        """`C45.GT.dev`: S f g x => (dev f) (dev x) ((dev g) (dev x)); app t u => (dev t) (dev u)."""
        if t <= 0: return t
        r = self.devm.get(t)
        if r is not None: return r
        F, X = self.F, self.X
        f, x = F[t], X[t]
        if f > 0 and F[f] > 0 and F[F[f]] == 0:
            dx = self.dev(x)
            r = self.app(self.app(self.dev(X[F[f]]), dx), self.app(self.dev(X[f]), dx))
        else:
            r = self.app(self.dev(f), self.dev(x))
        self.devm[t] = r
        return r

    def devn(self, t, n):
        for _ in range(n): t = self.dev(t)
        return t

    def tsize(self, t, memo=None):
        """number of leaves of the tree."""
        if memo is None: memo = {}
        if t <= 0: return 1
        r = memo.get(t)
        if r is None: r = memo[t] = self.tsize(self.F[t], memo) + self.tsize(self.X[t], memo)
        return r

    def label(self, t):
        """the constant occurrences of the tree, left to right, as c 1 .. c m (breaks sharing); (L*, m)."""
        cnt = [0]

        def go(v):
            if v < 0:
                cnt[0] += 1; return self.c(cnt[0])
            if v == 0: return 0
            a = go(self.F[v]); return self.app(a, go(self.X[v]))
        r = go(t)
        return r, cnt[0]

    def relabel(self, t, f, memo=None):
        """every constant c j replaced by c (f j)."""
        if memo is None: memo = {}
        if t == 0: return 0
        if t < 0: return self.c(f(self.cidx(t)))
        r = memo.get(t)
        if r is None: r = memo[t] = self.app(self.relabel(self.F[t], f, memo), self.relabel(self.X[t], f, memo))
        return r

    def erase(self, t):
        """`TwinInvSep.erase`: every constant read as c 0."""
        return self.relabel(t, lambda j: 0)

    def subst2(self, x, t, memo=None):
        """`TwinInvSep.subst2`: the constant c 2 replaced by x."""
        if memo is None: memo = {}
        if t == 0: return 0
        if t < 0: return x if self.cidx(t) == 2 else t
        r = memo.get(t)
        if r is None: r = memo[t] = self.app(self.subst2(x, self.F[t], memo), self.subst2(x, self.X[t], memo))
        return r

    def applied_ge1(self, j, t):
        """`TwinElim.appliedGE j 1`: every occurrence of c j heads a spine with at least one argument."""
        seen = set(); st = [(t, 0)]
        while st:
            u, n = st.pop()
            key = (u, min(n, 1))
            if key in seen: continue
            seen.add(key)
            if u < 0:
                if self.cidx(u) == j and n < 1: return False
            elif u > 0:
                st.append((self.F[u], n + 1)); st.append((self.X[u], 0))
        return True

    def applied_labels(self, t):
        """the labels all of whose occurrences in t are function parts (DAG walk)."""
        bad = set(); seen = set(); st = [t]; occ = set()
        if t < 0: bad.add(self.cidx(t))
        while st:
            u = st.pop()
            if u <= 0 or u in seen: continue
            seen.add(u); f, x = self.F[u], self.X[u]
            if f < 0: occ.add(self.cidx(f))
            if x < 0: occ.add(self.cidx(x)); bad.add(self.cidx(x))
            st.append(f); st.append(x)
        return occ - bad

    def to_lean(self, t, memo):
        """the `GT Nat` literal (`TwinElim.Lit`: s, y0, y1, y2, a)."""
        if t == 0: return 's'
        if t < 0: return 'y%d' % self.cidx(t)
        r = memo.get(t)
        if r is None:
            f, x = self.F[t], self.X[t]
            fs = self.to_lean(f, memo); xs = self.to_lean(x, memo)
            r = memo[t] = 'a %s %s' % (fs if f <= 0 else '(' + fs + ')', xs if x <= 0 else '(' + xs + ')')
        return r


class Reader:
    """`TwinRouteH` reading with the uniform state map (every constant at σ): stH, headOkH, anchoredH, rhH, nodeAtH,
    ySpineH, spineC, tokH, extractH."""

    def __init__(self, S, sg):
        self.S = S; self.sg = sg; self.m = {}

    def st(self, t):
        if t == 0: return 0
        if t < 0: return self.sg
        r = self.m.get(t)
        if r is None:
            stack = [t]
            while stack:
                u = stack[-1]
                if u in self.m: stack.pop(); continue
                f, x = self.S.F[u], self.S.X[u]
                need = [v for v in (f, x) if v > 0 and v not in self.m]
                if need: stack.extend(need); continue
                self.m[u] = R5.d(self._st0(f), self._st0(x)); stack.pop()
            r = self.m[t]
        return r

    def _st0(self, v):
        return 0 if v == 0 else (self.sg if v < 0 else self.m[v])

    def head_ok(self, f):
        if f == 0: return True
        if f < 0: return False
        if self.S.F[f] == 0: return True
        return self.st(f) == 34

    def anchored(self, t):
        while t > 0:
            if not self.head_ok(self.S.F[t]): return False
            t = self.S.X[t]
        return True

    def rh(self, t):
        n = 0
        while t > 0: t = self.S.X[t]; n += 1
        return n

    def node_at(self, j, t):
        while t > 0:
            if self.rh(self.S.X[t]) + 1 == j: return t
            t = self.S.X[t]
        return t if j == 0 else None

    def yspine(self, t):
        while t > 0: t = self.S.X[t]
        return t < 0

    def spineC(self, t):
        while t > 0: t = self.S.X[t]
        return self.S.cidx(t) if t < 0 else None

    def tok(self, k, t):
        F, X = self.S.F, self.S.X
        if k.startswith('node'):
            n = self.node_at(int(k[4:]), t)
            if n is None: return None
            return n if (not self.yspine(n)) and self.anchored(n) else None
        if t <= 0: return None
        f, x = F[t], X[t]
        if k == 's1': return X[f] if f > 0 and F[f] == 0 else None
        if k == 's2': return x if f > 0 and F[f] == 0 else None
        if k == 'sc': return x if f == 0 else None
        if k == 'nf': return f if self.st(f) == 34 else None
        if k == 'na': return x if self.st(f) == 34 else None
        raise ValueError(k)

    def extract(self, beta, t):
        for k in beta:
            t = self.tok(k, t)
            if t is None: return None
        return t


def gk_cert_ok(S, sg, j, t, k, beta):
    """`TwinInvSep.gkCertOKH (fun _ => sg) j t k beta`."""
    R = Reader(S, sg)
    E = R.extract(beta, S.devn(t, k))
    return E is not None and R.spineC(E) == j


def instance(S, fx, e):
    """the Lean data of one fixture record: C0, L (relabelled), the eliminated label set, x2, σ."""
    C0 = S.of_tuple(R5.parse(e['t']))
    u = S.devn(C0, e['k0'])
    Ls, m = S.label(u)
    E = S.applied_labels(S.devn(Ls, e['n']))
    fin = e['final']
    L = S.relabel(Ls, lambda j: 2 if j in E else (0 if j == fin else 1))
    tau1, tau2, sg = fx['pairs'][e['pair']]
    x2 = S.of_tuple(R5.parse(tau2))
    return {'C0': C0, 'u': u, 'L': L, 'm': m, 'E': E, 'x2': x2, 'sg': sg}


def check(S, fx, e):
    d = instance(S, fx, e)
    L, x2, sg = d['L'], d['x2'], d['sg']
    v = S.subst2(x2, L)
    r = {'m': d['m'], 'E': len(d['E']),
         'final_not_E': e['final'] not in d['E'] and 1 <= e['final'] <= d['m'],
         'he': S.erase(L) == d['u'],
         'ha': S.applied_ge1(2, S.devn(L, e['n'])),
         'ha0_false': not S.applied_ge1(2, L),
         'final_free': not S.applied_ge1(0, S.devn(L, e['n'])),
         'cert': gk_cert_ok(S, sg, 0, v, e['round'], e['beta']),
         'neg_drop': not gk_cert_ok(S, sg, 0, v, e['round'], e['beta'][:-1])}
    r['ok'] = (r['m'] == e['occ'] and r['E'] == e['nE'] and r['final_not_E'] and r['he'] and r['ha']
               and r['ha0_false'] and r['final_free'] and r['cert'] and r['neg_drop'])
    return r


# ---------------- Lean emission ----------------
def lean_dot(t):
    """a `Tm` literal with constructor dot-notation."""
    if t == 'S': return '.S'
    if t == 'y': return '.c true'
    return '.app (%s) (%s)' % (lean_dot(t[0]), lean_dot(t[1]))


def lean_tok(b):
    return '(.node %s)' % b[4:] if b.startswith('node') else '.' + b


def lean_beta(beta):
    return '[' + ', '.join(lean_tok(b) for b in beta) + ']'


HEAD = '''-- generated by probes/stage530_defercert.py emit; do not edit by hand
--! # Stage 530: %s separated for P1–P4 by deferred Lemma E elimination (R68 §1.1–§1.2)
-- `%s` (%s).
-- The labelling of `dev^[%d] C0` has %d constant occurrences; the %d labels all of whose copies are applied in
-- `dev^[%d] L` are eliminated (`c 2`), the final label is `c 0`, the others `c 1`; a heterogeneous route on a
-- Gross–Knuth iterate of `subst2 x₂ L` ends in `c 0`; `TwinInvSep.sep_of_elim_defer`. Data: fixture
-- `probes/stage530_defercert_fixture.json` (Stage 529's `sepcerts.jsonl`).
import CombinatorCalculusPlayground.Universality.TwinInvariantSep

set_option Elab.async false
-- the labelled iterate `L_%s` (%d leaves) needs more than the default recursion depth of the elaborator.
set_option maxRecDepth 100000

namespace TwinInvDeferCerts

open C45 (GT Tm)
open TwinInvSep (gkCertOKH erase subst2 sep_of_elim_defer)
open TwinElim.Lit

/-- the constant `c 2` (the eliminated labels). -/
private abbrev y2 : GT Nat := .c 2
'''


def member_file(S, fx, nm, recs):
    e0 = recs[0]
    d = instance(S, fx, e0)
    t = R5.parse(e0['t'])
    memo = {}
    n, k0 = e0['n'], e0['k0']
    desc = 't₃' if nm == 't3' else 'the conveyor member `%s`' % nm
    L = [HEAD % (desc, e0['t'], e0['note'], k0, d['m'], len(d['E']), n, nm, S.tsize(d['L']))]
    L += ['/-- `%s` = `%s` (%d leaves). -/' % (nm, e0['t'], R5.size(t)),
          'def %s : Tm := %s\n' % (nm, lean_dot(t)),
          '/-- `%s` is an H-rejected one-`Y` term [kernel]. -/' % nm,
          'theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false := by decide +kernel\n'
          % (nm, nm, nm),
          '/-- `%s` with the hole as `c 0`. -/' % nm,
          'def C0_%s : GT Nat := %s\n' % (nm, S.to_lean(d['C0'], memo)),
          'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, nm),
          '/-- `dev^[%d] C0_%s` labelled: the %d labels applied in `dev^[%d]` of the labelling `c 2`, the final label\n'
          '(occurrence %d of %d) `c 0`, the others `c 1`. -/' % (k0, nm, len(d['E']), n, e0['final'], d['m']),
          'def L_%s : GT Nat := %s\n' % (nm, S.to_lean(d['L'], memo)),
          '/-- the labelling erases to the Gross–Knuth iterate [kernel]. -/',
          'theorem he_%s : erase L_%s = C45.GT.dev^[%d] C0_%s := by decide +kernel\n' % (nm, nm, k0, nm),
          '/-- the eliminated label is applied in `dev^[%d] L_%s` [kernel]. -/' % (n, nm),
          'theorem ha_%s : TwinElim.appliedGE 2 1 (C45.GT.dev^[%d] L_%s) = true := by decide +kernel\n' % (nm, n, nm),
          '/-- negative control: the eliminated label is **not** applied in `L_%s` itself, so the deferral is needed\n'
          '(`TwinInvSep.sep_of_elim` does not apply) [kernel]. -/' % nm,
          'theorem ha0_%s : TwinElim.appliedGE 2 1 L_%s = false := by decide +kernel\n' % (nm, nm),
          '/-- negative control: the final label is not applied in `dev^[%d] L_%s` (it could not be eliminated)\n'
          '[kernel]. -/' % (n, nm),
          'theorem final_free_%s : TwinElim.appliedGE 0 1 (C45.GT.dev^[%d] L_%s) = false := by decide +kernel\n'
          % (nm, n, nm)]
    for e in recs:
        p = e['pair']; t1n, t2n, tp, cls, suf = LEAN_PAIR[p]
        x2 = S.to_lean(S.of_tuple(R5.parse(fx['pairs'][p][1])), memo); sg = fx['pairs'][p][2]
        nmx = '%s_%s' % (nm, p)
        hsuf = suf or 'TwinFinalHit.rhSuf_of_rh_eq %s.ne (%s.1.trans %s.2.1.symm)' % (tp, cls, cls)
        L += ['/-- the embedding of `%s`. -/' % t2n,
              'theorem emb_%s : TwinKappa.emb %s = some (%s) := by decide\n' % (nmx, t2n, x2),
              '/-- the route at σ = %d on Gross–Knuth iterate %d of the eliminated context (%d tokens) [kernel]. -/'
              % (sg, e['round'], len(e['beta'])),
              'theorem cert_%s : gkCertOKH (fun _ => %d) 0 (subst2 (%s) L_%s) %d %s = true := by decide +kernel\n'
              % (nmx, sg, x2, nm, e['round'], lean_beta(e['beta'])),
              '/-- negative control: without its last token the route does not end in `c 0` [kernel]. -/',
              'theorem cert_drop_%s : gkCertOKH (fun _ => %d) 0 (subst2 (%s) L_%s) %d %s = false := by decide +kernel\n'
              % (nmx, sg, x2, nm, e['round'], lean_beta(e['beta'][:-1])),
              '/-- **%s separated for %s** [kernel] (R68 §1.2): the twin fillings of the H-rejected context `back %s`\n'
              'are not joinable (deferred Lemma E elimination + a Gross–Knuth heterogeneous route). -/' % (nm, p, nm),
              'theorem sep_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s) := by' % (nmx, nm, t1n, nm, t2n),
              '  rw [← ctx_%s]' % nm,
              '  exact sep_of_elim_defer %s %s.2.2.1 %s.2.2.2 (%s) he_%s ha_%s emb_%s cert_%s\n'
              % (tp, cls, cls, hsuf, nm, nm, nmx, nmx)]
    L.append('end TwinInvDeferCerts\n')
    return '\n'.join(L)


def members(fx):
    out = []
    for e in fx['sep']:
        if e['name'] not in out: out.append(e['name'])
    return out


def file_of(nm):
    return os.path.join(U, 'TwinInvariantDeferCerts%s.lean' % nm.upper())


def build(fx, names=None):
    files = {}
    for nm in (names or members(fx)):
        S = Store()
        files[file_of(nm)] = member_file(S, fx, nm, [e for e in fx['sep'] if e['name'] == nm])
    return files


def run_checks(fx):
    res = {}
    for nm in members(fx):
        S = Store()
        for e in fx['sep']:
            if e['name'] == nm: res['%s_%s' % (nm, e['pair'])] = check(S, fx, e)
        t = R5.parse([e for e in fx['sep'] if e['name'] == nm][0]['t'])
        res['%s_rej' % nm] = {'ok': (not R5.hacc(t)) and R5.show(t).count('y') == 1}
    return res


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
