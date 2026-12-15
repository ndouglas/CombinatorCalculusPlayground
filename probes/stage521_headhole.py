# Stage 521: the head-hole certificates of R63 §2.2 pinned in the kernel, a Python checker, and the emitter of the
# decide-checked Lean data `CombinatorCalculusPlayground/Universality/TwinHeadHoleCerts*.lean` (checked there by
# `TwinElim.bundleOK` / `bundleNeg` / `rowsOK` with `decide +kernel`; soundness `TwinElim.bundleOK_sound`,
# `TwinElim.HCert.separates`, `TwinElim.HRow.sideRule`).
#
# Data: the committed fixture probes/stage521_headhole_fixture.json (provenance inside): R62's 184 H-rejected two-hole
# head-hole placements <= 9 leaves with their certified maps in {23,24,25}^2 (R62's hetcert verdict, [checked in
# Python]) and the 834 C-level certificates of the Stage 520 review (hetcert.find on C, final constant = the head
# hole). The placement list (R62's Python enumeration + H verdict) and the certified-map sets (R62's hetcert verdict)
# are a Python verdict, NOT regenerated here; coverage of the certified maps by the certificates is checked here in
# Python; each certificate is re-checked here and in the kernel (kernel per certificate).
#   check      — own replay, own two-constant reading (state map c0 -> a, c1 -> b; headOk / anchored / tokens as in
#                TwinRouteH.extractH), final constant, and extraction with SpineBottom's pure semantics on fillings by
#                sample normal ClsFH0 fillers at both constants (Lemma C^H).
#   negatives  — per placement and uncertified map m in {23,24,25}^2, the certificate of the certified map with the
#                same head-hole state m[i] and applied-hole state 23 (23 is certified for every placement), read at m:
#                only the applied-hole state changes, and it must fail; and every certificate with the wrong final
#                constant.
#   elim_rows  — Lemma E's hypothesis per placement: the applied hole j occurs only applied in C (172) or in C's R0
#                normal form (12), reached by recorded redex paths [kernel: valid S-steps + appliedGE j 1 + only c0, c1;
#                Python: the paths are leftmost-outermost and end in the normal form]. Each certificate is paired in
#                the kernel with the row of its context whose applied hole is the non-final constant (`pairedOK`).
# CLI:  python3 probes/stage521_headhole.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage521_headhole.py check    (re-checks only; exit 1 on a failure)
import collections, json, os, sys

import stage517_routecert as R5

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
U = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality')
FIXTURE = os.path.join(HERE, 'stage521_headhole_fixture.json')
STATES = (23, 24, 25)
MAPS = [(a, b) for a in STATES for b in STATES]
CHUNK = 100
USAGE = 'usage: stage521_headhole.py emit|check'

parse, leaf, d = R5.parse, R5.leaf, R5.d


# ---------------- fixture ----------------
def _tok(s):
    return ('node', int(s[4:])) if s.startswith('node') else (s,)


def load_fixture(path=FIXTURE):
    """(placements, certs): placement dicts t (parsed), ts, ok (map tuples), src, j, i, nf; cert dicts p, map, fin,
    steps (bit lists), beta (token tuples)."""
    F = json.load(open(path))
    P = []
    for r in F['placements']:
        assert len(r['rows']) == 1
        row = r['rows'][0]
        P.append(dict(ts=r['t'], t=parse(r['t']), ok=[tuple(m) for m in r['ok']], src=row['src'], j=row['j'],
                      i=row['i'], nf=parse(row['nf']) if 'nf' in row else None))
    C = [dict(p=c['p'], map=tuple(c['map']), fin=c['i'], steps=[[int(x) for x in q] for q in c['steps']],
              beta=[_tok(k) for k in c['beta'].split(',')] if c['beta'] else []) for c in F['certs']]
    return P, C


# ---------------- the two-constant reading ----------------
def st_map(m):
    def f(t):
        if t == 'S': return 0
        if t == 'y0': return m[0]
        if t == 'y1': return m[1]
        return d(f(t[0]), f(t[1]))
    return f


def headOk_map(m):
    stf = st_map(m)

    def f(h):
        if h == 'S': return True
        if isinstance(h, str): return False
        if h[0] == 'S': return True
        return stf(h) == 34
    return f


def replay(t, steps):
    return R5.replay(t, steps)


def fill2(taus, t):
    if t == 'y0': return taus[0]
    if t == 'y1': return taus[1]
    if isinstance(t, str): return t
    return (fill2(taus, t[0]), fill2(taus, t[1]))


def filler_pairs(m, per=3):
    return [(x, z) for x in R5.fillers(m[0])[:per] for z in R5.fillers(m[1])[:per]]


def check(c, P, taus=None):
    """'ok' or the first failure (TwinRouteH.certOKH, plus the filling comparison)."""
    t = P[c['p']]['t']
    D = replay(t, c['steps'])
    if D is None: return 'bad_steps'
    E = R5.extract(c['beta'], D, st_map(c['map']), headOk_map(c['map']), True)
    if E is None: return 'extract_fail'
    if leaf(E) != 'y%d' % c['fin']: return 'wrong_final'
    for tp in (filler_pairs(c['map']) if taus is None else taus):
        if R5.extract(c['beta'], fill2(tp, D), R5.st_pure, R5.headOk_pure, False) != fill2(tp, E):
            return 'fill_mismatch'
    return 'ok'


def negatives(FX):
    """{'map': at each uncertified map, the route of the certified map differing only at the applied hole (state 23),
    'fin': every certificate with the other final constant}."""
    P, C = FX
    by = {(c['p'], c['map']): c for c in C}
    neg_map = []
    for p, r in enumerate(P):
        for m in MAPS:
            if m in r['ok']: continue
            src = tuple(23 if h == r['j'] else m[h] for h in (0, 1))
            neg_map.append(dict(by[(p, src)], map=m, src=src))
    neg_fin = [dict(c, fin=1 - c['fin']) for c in C]
    return {'map': neg_map, 'fin': neg_fin}


# ---------------- Lemma E rows ----------------
def min_args(t, c):
    out = []

    def walk(u):
        n = 0
        while isinstance(u, tuple):
            walk(u[1]); u = u[0]; n += 1
        if u == c: out.append(n)
    walk(t)
    return min(out) if out else None


def lo_redex(t, path=()):
    if isinstance(t, tuple):
        if isinstance(t[0], tuple) and isinstance(t[0][0], tuple) and t[0][0][0] == 'S': return list(path)
        r = lo_redex(t[0], path + (0,))
        return r if r is not None else lo_redex(t[1], path + (1,))
    return None


def normalize(t, cap=3000):
    ps = []
    for _ in range(cap):
        p = lo_redex(t)
        if p is None: return t, ps
        ps.append(p); t = replay(t, [p])
    return None, ps


def elim_rows(P):
    rows = []
    for r in P:
        if r['src'] == 'C':
            assert min_args(r['t'], 'y%d' % r['j']) >= 1
            rows.append(dict(t=r['t'], j=r['j'], ps=[]))
        else:
            N, ps = normalize(r['t'])
            assert N is not None and N == r['nf'] and min_args(N, 'y%d' % r['j']) >= 1
            rows.append(dict(t=r['t'], j=r['j'], ps=ps))
    return rows


# ---------------- Lean emission ----------------
def lean_tm(t):
    if t == 'S': return 's'
    if t in ('y0', 'y1'): return t
    return 'a %s %s' % (_paren(t[0]), _paren(t[1]))


def _paren(t):
    return lean_tm(t) if isinstance(t, str) else '(' + lean_tm(t) + ')'


def lean_paths(steps):
    return '[' + ', '.join('[' + ', '.join('true' if i else 'false' for i in p) + ']' for p in steps) + ']'


def lean_toks(beta):
    return '[' + ', '.join('.node %d' % k[1] if k[0] == 'node' else '.' + k[0] for k in beta) + ']'


def lean_cert(c, P):
    return '⟨%d, %d, %d, %s, %s, %s⟩' % (c['map'][0], c['map'][1], c['fin'], lean_tm(P[c['p']]['t']),
                                         lean_paths(c['steps']), lean_toks(c['beta']))


HEADER = '''-- generated by probes/stage521_headhole.py emit; do not edit by hand
--! # Stage 521: %s
-- %s
import CombinatorCalculusPlayground.Universality.TwinElim

set_option Elab.async false

namespace TwinHeadHoleCerts

open C45 (GT)
open TwinElim (HCert HRow bundleOK bundleNeg rowsOK bundleOK_sound rowsOK_sound mp)
open TwinElim.Lit
'''


def chunks(L):
    return [L[i:i + CHUNK] for i in range(0, len(L), CHUNK)]


def emit_certs(FX):
    P, C = FX
    out = [HEADER % ('the 834 C-level head-hole certificates of R63 §2.2 and the 184 elimination rows',
                     'R62\'s 184 H-rejected two-hole placements <= 9 leaves (R62\'s Python enumeration and H verdict) with their\n'
                     '-- certified maps (σ₀, σ₁) in {23, 24, 25}² (R62\'s hetcert verdict) [both checked in Python, not regenerated\n'
                     '-- here; fixture probes/stage521_headhole_fixture.json]; coverage of the certified maps by the 834 certificates\n'
                     '-- [checked in Python, emitter / test]. Kernel per certificate: each passes `certOKH` on C, ending in the head\n'
                     '-- hole (`bundleOK`, `decide +kernel`); `bundleOK_sound` gives XEFH0H, `TwinElim.HCert.separates` Lemma 2E.\n'
                     '-- Rows: the applied hole occurs only applied in C or in a recorded S-reduct of C (`rowsOK`: replay +\n'
                     '-- `appliedGE j 1` + only c₀, c₁; that the reduct is the leftmost-outermost R₀ normal form is a Python fact),\n'
                     '-- Lemma E\'s hypothesis (`TwinElim.HRow.sideRule`, `HRow.joinable_pair2`); `pairedOK`: each certificate\'s\n'
                     '-- context has a row whose applied hole is the non-final constant.')]
    oks = []
    for n, ch in enumerate(chunks(C)):
        nm = 'certs_%d' % n
        out.append('/-- certificates, chunk %d (%d). -/' % (n, len(ch)))
        out.append('def %s : List HCert := [\n  %s]\n' % (nm, ',\n  '.join(lean_cert(c, P) for c in ch)))
        out.append('theorem %s_ok : bundleOK %s = true := by decide +kernel\n' % (nm, nm))
        out.append('theorem %s_sound : ∀ e ∈ %s, TwinRouteH.XEFH0H (mp e.a e.b) e.fin e.C :=\n'
                   '  bundleOK_sound %s_ok\n' % (nm, nm, nm))
        oks += [nm + '_ok', nm + '_sound']
    rows = elim_rows(P)
    nrc = len(chunks(rows))
    for n, ch in enumerate(chunks(rows)):
        nm = 'rows_%d' % n
        out.append('/-- elimination rows, chunk %d (%d). -/' % (n, len(ch)))
        out.append('def %s : List HRow := [\n  %s]\n' % (nm, ',\n  '.join(
            '⟨%s, %d, %s⟩' % (lean_tm(r['t']), r['j'], lean_paths(r['ps'])) for r in ch)))
        out.append('theorem %s_ok : rowsOK %s = true := by decide +kernel\n' % (nm, nm))
        out.append('theorem %s_sound : ∀ r ∈ %s, ∃ C\', C45.GT.Steps r.C C\' ∧ TwinElim.appliedGE r.j 1 C\' = true :=\n'
                   '  rowsOK_sound %s_ok\n' % (nm, nm, nm))
        oks += [nm + '_ok', nm + '_sound']
    out.append('/-- all elimination rows. -/')
    out.append('def allRows : List HRow := %s\n' % ' ++ '.join('rows_%d' % n for n in range(nrc)))
    for n in range(len(chunks(C))):
        nm = 'certs_%d' % n
        out.append('theorem %s_paired : TwinElim.pairedOK %s allRows = true := by decide +kernel\n' % (nm, nm))
        oks.append(nm + '_paired')
    out.append(NONVAC)
    oks += ['C0_entry', 'C0_separated']
    out.append('end TwinHeadHoleCerts\n')
    return '\n'.join(out), oks


NONVAC = '''/-- the bundle's second entry is `TwinElim.Ex.C0_cert`'s certificate (`S S S (S y₀) (y₁ S)` at (24, 23), final y₀). -/
theorem C0_entry : certs_0[1]? = some ⟨24, 23, 0, TwinElim.Ex.C0, [[false], [], []], [.na, .na, .s1]⟩ := rfl

/-- **non-vacuity of the bundle** [kernel]: the bundle entry separates P1's sides at y₀ with κ's (different) sides at
y₁, via `HCert.separates`. -/
theorem C0_separated : ¬ Joinable (TwinRouteH.fillH (TwinElim.pair2 twin₁ TwinKappa.κ₁) TwinElim.Ex.C0)
    (TwinRouteH.fillH (TwinElim.pair2 twin₂ TwinKappa.κ₂) TwinElim.Ex.C0) :=
  TwinElim.HCert.separates (TwinElim.bundleOK_mem certs_0_ok (List.mem_of_getElem? C0_entry))
    TwinElim.Ex.cls_twin₁ TwinElim.Ex.cls_twin₂ TwinElim.Ex.cls_κ₁ TwinElim.Ex.cls_κ₂ C43P.tp_P1.n₁ C43P.tp_P1.n₂
    TwinElim.Ex.P1_rhSuf
'''


def emit_neg(FX):
    P, _ = FX
    negs = negatives(FX)
    out = [HEADER % ('negative controls for the head-hole certificates',
                     'neg_map: at every uncertified map in {23, 24, 25}² (%d; R62\'s Python verdict says no route exists there),\n'
                     '-- the certificate of the certified map that differs only at the applied hole (state 23 there), so only the\n'
                     '-- applied-hole state changes; neg_fin: every certificate with the wrong final constant (%d).\n'
                     '-- Each chunk: `bundleNeg` (every entry fails `certOKH`) by `decide +kernel`.'
                     % (len(negs['map']), len(negs['fin'])))]
    oks = []
    for key in ('map', 'fin'):
        for n, ch in enumerate(chunks(negs[key])):
            nm = 'neg_%s_%d' % (key, n)
            out.append('/-- negative controls (%s), chunk %d (%d). -/' % (key, n, len(ch)))
            out.append('def %s : List HCert := [\n  %s]\n' % (nm, ',\n  '.join(lean_cert(c, P) for c in ch)))
            out.append('theorem %s_ok : bundleNeg %s = true := by decide +kernel\n' % (nm, nm))
            oks.append(nm + '_ok')
    out.append('end TwinHeadHoleCerts\n')
    return '\n'.join(out), oks


PIN_AX = {'C0_separated': '[propext, Quot.sound]'}


def files(FX):
    out = {}
    t1, o1 = emit_certs(FX)
    t2, o2 = emit_neg(FX)
    out[os.path.join(U, 'TwinHeadHoleCerts.lean')] = t1
    out[os.path.join(U, 'TwinHeadHoleCertsNeg.lean')] = t2
    pin = ['-- generated by probes/stage521_headhole.py emit; do not edit by hand',
           '--! # Stage 521: axiom pins for the decide-checked head-hole bundles (TwinHeadHoleCerts*.lean)',
           'import CombinatorCalculusPlayground.Universality.TwinHeadHoleCerts',
           'import CombinatorCalculusPlayground.Universality.TwinHeadHoleCertsNeg', '']
    for o in o1 + o2:
        ax = PIN_AX.get(o, '[propext, Quot.sound]' if o.endswith('_sound') else '[propext]')
        msg = 'does not depend on any axioms' if o.endswith('_paired') else 'depends on axioms: %s' % ax
        pin.append("/-- info: 'TwinHeadHoleCerts.%s' %s -/" % (o, msg))
        pin.append('#guard_msgs in #print axioms TwinHeadHoleCerts.%s' % o)
    out[os.path.join(U, 'TwinHeadHoleCertsPins.lean')] = '\n'.join(pin) + '\n'
    return out


def main(argv):
    if len(argv) != 2 or argv[1] not in ('emit', 'check'): print(USAGE); return 2
    FX = load_fixture()
    P, C = FX
    cnt = collections.Counter(check(c, P) for c in C)
    negs = negatives(FX)
    ncnt = collections.Counter((k, check(c, P) == 'ok') for k in negs for c in negs[k])
    cover = {(c['p'], c['map']) for c in C} == {(p, m) for p, r in enumerate(P) for m in r['ok']}
    rows = elim_rows(P)
    print('certificates', dict(cnt), 'negatives (kind, passes)', dict(ncnt), 'coverage', cover, 'rows', len(rows))
    if set(cnt) != {'ok'} or any(ok for (_, ok) in ncnt) or not cover: return 1
    if argv[1] == 'emit':
        for path, text in files(FX).items():
            open(path, 'w').write(text); print('wrote', os.path.relpath(path, ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
