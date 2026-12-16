# Stage 539: R73's one-sided certificates pinned in the kernel — the emitter of the decide-checked Lean files
# `CombinatorCalculusPlayground/Universality/TwinLemmaBCerts<k>.lean`, reusing the Stage 537 checker and emitter
# (`stage537_onesided.check`, `emit_term`, `emit_cert_body`; the Lean side is `TwinPStar.oneOK` and
# `TwinPStar.not_joinable_of_oneOK` / `…₂`: H_s by the certificate, then Theorem A*).
#
# Instances (R73, `docs/rta97-r73-recon-2026-12-16.md`):
#   * Task 1 (§2.2): the 17 C74-failure census terms (16 frozen + the non-frozen `S (S (S S) S S S (S S S y))`) x P1-P4
#     = 68 items; per item the cheapest (fewest redex matches) of its H1 / H2 certificates; vacuous (`vac_*`).
#     Items above MAX_MATCHES are left out (recorded in the fixture's `excluded`).
#   * §4: the 52 headline instances (H-rejected; twin-free by exhaustion and y-active per R73 [Python]; tau_s literally applied in the
#     context), smallest first, the first NV_TAKE of them; non-vacuous only at the start term (`runs_*`: tau_s has one
#     run state, never an argument nor the root; R73 review m1).
# Controls (kernel): on the first headline instance, adding a transition with tau_s's run state as argument is
# rejected (`ctl_arg`); on the first Task 1 item, dropping a transition (one whose drop the Python checker rejects)
# is rejected (`ctl_drop`).
# Data: the committed fixture probes/stage539_onesided_fixture.json, selected from R73's untracked fixtures
# (probes/prototypes/stage538/{t1,nonvac}_certs_fixture.json; directory $S539_SRC).
# CLI:  python3 probes/stage539_onesided.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage539_onesided.py check    (re-checks only; exit 1 on a failure)
#       python3 probes/stage539_onesided.py fixture  (selects from $S539_SRC and writes the fixture)
import json, os, sys

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage539_onesided_fixture.json')
SRC = os.environ.get('S539_SRC', os.path.join(HERE, 'prototypes', 'stage538'))
USAGE = 'usage: stage539_onesided.py emit|check|fixture'
MAX_MATCHES = 100000      # Task 1 items whose cheapest certificate has more redex matches are left out
NV_TAKE = 52              # headline instances pinned (smallest first)
FILE_MATCHES = 200000     # redex matches per generated Lean file (a new file starts above this)
PAIRS = ['P1', 'P2', 'P3', 'P4']
NONFROZEN = 'S (S (S S) S S S (S S S y))'   # the 17th, non-frozen C74-failure term (R72 §2.2)


def label(c):
    return 'R73 `tac` (small-exact truncation completion), L = %d, K = %d' % (c['L'], c['K'])


# ---------------- the fixture (selection from R73's fixtures) ----------------
def select():
    t1 = json.load(open(os.path.join(SRC, 't1_certs_fixture.json')))['certs']
    nv = json.load(open(os.path.join(SRC, 'nonvac_certs_fixture.json')))['certs']
    terms = []
    by = {}
    for c in t1:
        if c['term'] not in terms: terms.append(c['term'])
        by.setdefault((c['term'], c['pair']), []).append(c)
    assert len(terms) == 17 and len(by) == 68
    certs, excluded = [], []
    for k, term in enumerate(terms, 1):
        for p in PAIRS:
            c = min(by[(term, p)], key=lambda e: (e['matches'], len(e['trans'])))
            e = dict(c, name='ft%d' % k, group='task1', source=c['name'])
            if c['matches'] > MAX_MATCHES:
                excluded.append({'term': term, 'pair': p, 'side': c['side'], 'matches': c['matches'],
                                 'transitions': len(c['trans']) // 3, 'source': c['name']})
            else:
                certs.append(e)
    head = sorted((c for c in nv if c.get('y_active') and c.get('tf_exhaustive')),
                  key=lambda e: (e['matches'], len(e['trans']), e['term'], e['pair'], e['side']))
    assert len(head) == 52
    for k, c in enumerate(head[:NV_TAKE], 1):
        certs.append(dict(c, name='nv%d' % k, group='headline', source=c['name']))
    for e in certs:
        e['pinned535'] = None
    return certs, excluded


def build_fixture():
    certs, excluded = select()
    for e in certs:
        r = O.check(O.unflat(e))
        assert r['ok'], (e['name'], e['pair'], e['side'], r)
        assert r['matches'] == e['matches']
        assert r['runs_tau'] == (0 if e['group'] == 'task1' else 1), (e['name'], r['runs_tau'])
    prov = ('Stage 539 fixture: one-sided certificates of R73 (Stage 538) selected from the untracked '
            'probes/prototypes/stage538/t1_certs_fixture.json (Task 1: the 17 C74-failure census terms x P1-P4, per '
            'item the certificate side with the fewest redex matches; items above %d matches excluded) and '
            'nonvac_certs_fixture.json (the 52 headline instances: y_active and tf_exhaustive, smallest first, the '
            'first %d). Built by R73\'s tac engine (mode 538), accepted by stage537_onesided.check and '
            'stage538/check.py. Leaf S -> 0, y -> 1; trans flat q1, q2, q, ...; source = the R73 name.'
            % (MAX_MATCHES, NV_TAKE))
    return {'provenance': prov, 'certs': certs, 'excluded': excluded}


def load_fixture():
    return json.load(open(FIXTURE))


# ---------------- the controls ----------------
def runs_of(c):
    _, tb, _, _ = O.sides_of(c['pair'], c['side'])
    return sorted(I.run_states(I.index(c['trans']), R5.parse(tb)))


def ctl_arg(c):
    """`c` with a transition (0, q_tau, root) added: tau_s's run state as an argument."""
    q = runs_of(c)[0]
    return dict(c, trans=c['trans'] + [[0, q, c['root']]])


def ctl_drop(c):
    """`c` with the first transition dropped whose removal the checker rejects."""
    for i in range(len(c['trans'])):
        d = dict(c, trans=c['trans'][:i] + c['trans'][i + 1:])
        if not O.check(d)['ok']:
            return d, i
    raise AssertionError('no rejected drop')


# ---------------- Lean emission ----------------
HEAD = '''-- generated by probes/stage539_onesided.py emit; do not edit by hand
--! # Stage 539: R73's one-sided certificates pinned in the kernel (part %d of %d)
-- %s
-- Each certificate: an automaton for the **pure** filling `C[τ^{3-s}]` as a lookup table `T2_*` (`TwinPPA.tlit`) with
-- adjacency lists `O_*`, one `decide +kernel` per check — the table (`out_*`), (M) (`mem_*`), (C) (`closed_*`, split
-- by first argument state when large), no run state of `τ^s` in argument position (`arg_*`) or at the root
-- (`root_*`) —, `TwinPStar.oneOK` (`one_*`), and the separation `sep_*` by `TwinPStar.not_joinable_of_oneOK` (H₁) /
-- `…₂` (H₂), with `sepB_*` on `C45.back`. Engine: R73's `tac`. Data: fixture `probes/stage539_onesided_fixture.json`.
-- The parts import each other in a chain, so that they are checked one after the other (memory).
%s

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace TwinLemmaBCerts

open C45 (GT Tm)
open TwinPP (at2 ofT sub)
open TwinObstr (toY)
open TwinElim.Lit
'''


def blocks(fx):
    """[(matches, lines)] — one block per term (its term definition and its certificates)."""
    certs = [O.unflat(e) for e in fx['certs']]
    out, seen = [], {}
    for c in certs:
        if c['name'] not in seen:
            seen[c['name']] = len(out)
            if c['group'] == 'task1':
                frozen = 'non-frozen' if c['term'] == NONFROZEN else 'frozen'
                note = (' Task 1 of R73: a %s C74-failure census term (R72 §2.2). For each pinned item the forbidden '
                        'side never occurs in a reduct of the pure filling (`vac_*`) [kernel]; that no filling builds '
                        'any P1–P4 side is R73 §2.2 [checked in Python, R73].' % frozen)
            else:
                note = (' R73 §4 headline instance: H-rejected and one-hole [kernel]; the forbidden side literally '
                        'applied, with one run state, never an argument nor the root (`runs_*`) [kernel]; twin-free, '
                        'y-active and the side consumed by the first step [checked in Python, R73].')
            out.append([0, ['-- ### `%s`' % c['name']] + O.emit_term(c['name'], c['term'], note)])
        b = out[seen[c['name']]]
        b[0] += c['matches']
        b[1] += ['-- #### `%s` at %s, %s' % (c['name'], c['pair'], c['side'])]
        b[1] += O.emit_cert_body(c, label(c), None if c['group'] == 'task1' else runs_of(c))
    # the four-pair summaries of the Task 1 terms
    for nm, k in seen.items():
        cs = [c for c in certs if c['name'] == nm]
        if cs[0]['group'] == 'task1' and sorted(c['pair'] for c in cs) == PAIRS:
            seps = []
            for p in PAIRS:
                c = [x for x in cs if x['pair'] == p][0]
                n1, n2 = A.PAIR_TWINS[p]
                seps.append(('¬ Joinable (fill (TwinEQ.toCtx C0_%s) %s) (fill (TwinEQ.toCtx C0_%s) %s)' % (nm, n1, nm, n2),
                             'sep_%s_%s_%s' % (nm, p, c['side'])))
            out[k][1] += ['/-- **`%s` is separated at all four pairs P1–P4** [kernel] (one-sided certificates + Theorem A*). -/'
                          % nm,
                          'theorem %s_sep4 :\n    %s :=' % (nm, ' ∧\n    '.join(s for s, _ in seps)),
                          '  ⟨%s⟩\n' % ', '.join(t for _, t in seps)]
    return out


def emit_controls(fx):
    certs = [O.unflat(e) for e in fx['certs']]
    nv = [c for c in certs if c['group'] == 'headline'][0]
    t1 = [c for c in certs if c['group'] == 'task1'][0]
    L = ['-- ## Controls: mutated certificates are rejected by the check\n']
    for tag, c, doc in (('ctl_arg', ctl_arg(nv), 'the first headline certificate (`%s` at %s, %s) with a transition '
                         '`(0, q, root)` added, `q` the run state of the forbidden side: (A) fails'
                         % (nv['name'], nv['pair'], nv['side'])),
                        ('ctl_drop', ctl_drop(t1)[0], 'the first Task 1 certificate (`%s` at %s, %s) with transition '
                         '#%d dropped: (M) or (C) fails' % (t1['name'], t1['pair'], t1['side'], ctl_drop(t1)[1]))):
        c = dict(c, nstates=c['nstates'])
        _, _, nf, nb = O.sides_of(c['pair'], c['side'])
        L += A.emit_tab(tag, c, None, doc)[0]
        L += ['/-- **rejected** [kernel]: %s. -/' % doc,
              'theorem %s_rejected : TwinPStar.oneOK %d T2_%s (at2 [] O_%s) %d C0_%s %s %s = false := by decide +kernel\n'
              % (tag, c['nstates'], tag, tag, c['root'], c['name'], nb, nf)]
    return L


def files(fx):
    """group the term blocks into files of about FILE_MATCHES redex matches each."""
    groups, cur, acc = [], [], 0
    for m, lines in blocks(fx):
        if cur and acc + m > FILE_MATCHES:
            groups.append(cur); cur, acc = [], 0
        cur.append(lines); acc += m
    if cur: groups.append(cur)
    return groups


def out_path(k):
    return os.path.join(D.U, 'TwinLemmaBCerts%d.lean' % k)


def build(fx):
    groups = files(fx)
    n = len(groups)
    res = {}
    for k, g in enumerate(groups, 1):
        names = []
        for lines in g:
            names += [l.split('`')[1] for l in lines if l.startswith('-- #### ')]
        desc = '%d certificates: %s.' % (len(names), ', '.join('`%s`' % x for x in names))
        imp = ('import CombinatorCalculusPlayground.Universality.TwinPStar' if k == 1 else
               'import CombinatorCalculusPlayground.Universality.TwinLemmaBCerts%d' % (k - 1))
        L = [HEAD % (k, n, desc, imp)]
        for lines in g: L += lines
        if k == n: L += emit_controls(fx)
        L += ['end TwinLemmaBCerts\n']
        res[out_path(k)] = '\n'.join(L)
    return res


def run_checks(fx):
    res = {}
    for e in fx['certs']:
        c = O.unflat(e)
        r = O.check(c)
        r['ok'] = r['ok'] and r['runs_tau'] == (0 if e['group'] == 'task1' else 1)
        res['%s_%s_%s' % (e['name'], e['pair'], e['side'])] = r
    certs = [O.unflat(e) for e in fx['certs']]
    nv = [c for c in certs if c['group'] == 'headline'][0]
    res['ctl_arg'] = {'ok': not O.check(ctl_arg(nv))['ok']}
    return res


def main(argv):
    if len(argv) < 2 or argv[1] not in ('emit', 'check', 'fixture'): print(USAGE); return 2
    if argv[1] == 'fixture':
        fx = build_fixture()
        json.dump(fx, open(FIXTURE, 'w'), separators=(',', ':'))
        print('wrote', os.path.relpath(FIXTURE, D.ROOT), len(fx['certs']), 'certs,', len(fx['excluded']), 'excluded')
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
