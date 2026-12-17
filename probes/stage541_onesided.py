# Stage 541: R74's Task 2 one-sided certificates pinned in the kernel, with kernel non-vacuity — the emitter of the
# decide-checked Lean files `CombinatorCalculusPlayground/Universality/TwinPropNCerts<k>.lean`, reusing the Stage 537
# checker and emitter (`stage537_onesided.check`, `emit_term`, `emit_cert_body`; the Lean side is `TwinPStar.oneOK`
# and `TwinPStar.not_joinable_of_oneOK` / `…₂`: H_s by the certificate, then Theorem A*).
#
# Instances (R74, `docs/rta97-r74-recon-2026-12-16.md` §2), all H-rejected one-hole contexts where tau_s occurs in a
# proper reduct of the pure filling C[tau_{3-s}] and is always applied (`runs_*`: one run state, never an argument
# nor the root):
#   * `pt*`: the 8 created-and-persistent instances `S (S A_s) (S S S y) B_s` (every pair, both sides);
#   * `co*`: the 40 created-once instances (`S (S A_s) q B_s`, `S (S A_s) S B_s y`, wrappers), smallest first;
#   * `pe1`: the P3 instance where an applied element of Pre*(tau_s) reduces to tau_s;
#   * `sx*`: the 2 S S S y X instances (tau_s literally inside X, so not fresh);
#   * `ex*`: the 3 extra hunt certificates (t2d, t2e; R74 §2, not in R74's fixture; t2d's stale name "r73" dropped);
#   * `ft10` (optional, FT10_TAKE items): the frozen census term of Stage 539 with R74's L = 8, K = 2 certificates
#     (vacuous, `vac_*`).
# Non-vacuity in the kernel (`TwinPropN.nvB`, `nv_of_nvB`): for each Task 2 certificate, `nv_*` gives |P| pairwise
# distinct proper reducts of the pure filling (paths of `TwinPropN.red1` indices, found here by BFS) containing tau_s,
# none with tau_s unapplied; `fresh_*` that tau_s is not a subterm of the pure filling itself (all but `sx*`).
# Controls (kernel): on the first `pt` certificate, adding a transition with tau_s's run state as argument is rejected
# (`ctl_arg`), dropping a transition is rejected (`ctl_drop`); the start term is not a witness (`ctl_nv`).
# Data: the committed fixture probes/stage541_onesided_fixture.json, selected from R74's untracked fixtures
# (probes/prototypes/stage540/{t2_certs_fixture,ft10_certs_fixture}.json, t2d/t2e_tac.jsonl.certs.jsonl; $S541_SRC).
# CLI:  python3 probes/stage541_onesided.py emit     (re-checks, then writes the Lean files)
#       python3 probes/stage541_onesided.py check    (re-checks only; exit 1 on a failure)
#       python3 probes/stage541_onesided.py fixture  (selects from $S541_SRC and writes the fixture)
import json, os, sys

import stage517_routecert as R5
import stage530_defercert as D
import stage535_acert as A
import stage537_onesided as O
import stage539_onesided as M

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage541_onesided_fixture.json')
SRC = os.environ.get('S541_SRC', os.path.join(HERE, 'prototypes', 'stage540'))
USAGE = 'usage: stage541_onesided.py emit|check|fixture'
FILE_MATCHES = 200000     # redex matches per generated Lean file (a new file starts above this)
FT10_TAKE = [('P1', 'H1')]  # ft10 items pinned, as (pair, side); [] = none
NV_CAP = 3000             # BFS cap (terms) for the non-vacuity witnesses
NV_MAX = 12               # witnesses per certificate (the shallowest NV_MAX - 1 and the deepest)
FAMILY_NOTE = {
    'pt': 'created and persistent `S (S A_s) (S S S y) B_s` (R74 §2): `τ_s` is created by the first step and stays, '
          'applied, in further reducts because its argument keeps reducing',
    'co': 'created once (R74 §2): `S (S A_s) q B_s`, `S (S A_s) S B_s y` or a wrapper `S (…)` of one; a step creates '
          '`τ_s` applied (`S (S A_s) q B_s ⟶ τ_s (q B_s)`), and it is consumed at the next step [checked in Python]',
    'pe': 'an applied element of `P(τ_s)` reduces to `τ_s` (R74 §2, P3)',
    'sx': '`S S S y X` with `τ_s` literally inside `X` (R74 §2, SX family): not fresh',
    'ex': 'extra hunt certificate (R74 §2, `t2d` / `t2e`, not in R74\'s fixture)',
    'ft': 'The frozen C74-failure census term `ft10` of Stage 539 (R74 §3, L = 8, K = 2); vacuous',
}


# ---------------- terms, reducts (mirroring TwinPropN.red1) ----------------
def red1(t):
    if t in ('S', 'y'): return []
    f, x = t
    out = []
    if f not in ('S', 'y') and f[0] not in ('S', 'y') and f[0][0] == 'S':
        out.append(((f[0][1], x), (f[1], x)))
    out += [(g, x) for g in red1(f)]
    out += [(f, y) for y in red1(x)]
    return out


def has_sub(tau, u):
    st = [u]
    while st:
        v = st.pop()
        if v == tau: return True
        if v not in ('S', 'y'): st += [v[0], v[1]]
    return False


def unapplied(tau, u):
    if u == tau: return True
    st = [u]
    while st:
        v = st.pop()
        if v in ('S', 'y'): continue
        if v[1] == tau: return True
        st += [v[0], v[1]]
    return False


def follow(t, p):
    for i in p:
        r = red1(t)
        if i >= len(r): return None
        t = r[i]
    return t


def witnesses(c):
    """BFS of the pure filling: paths to proper reducts containing tau_s (shortest path each)."""
    tf, tb, _, _ = O.sides_of(c['pair'], c['side'])
    start = O.fill(R5.parse(c['term']), R5.parse(tf))
    tau = R5.parse(tb)
    seen = {start: []}
    layer = [start]
    found = []
    while layer and len(seen) < NV_CAP:
        nxt = []
        for u in layer:
            for i, v in enumerate(red1(u)):
                if v in seen or len(seen) >= NV_CAP: continue
                seen[v] = seen[u] + [i]
                nxt.append(v)
                if has_sub(tau, v):
                    assert not unapplied(tau, v), (c['term'], c['pair'], c['side'])
                    found.append(seen[v])
        layer = nxt
    if len(found) > NV_MAX:
        found = found[:NV_MAX - 1] + [found[-1]]
    return found, has_sub(tau, start), len(seen)


# ---------------- the fixture ----------------
def family(c):
    t = R5.parse(c['term'])
    tf, tb, _, _ = O.sides_of(c['pair'], c['side'])
    tau = R5.parse(tb)
    if c['term'].startswith('S y (S (S S) S (S (S S)) S S)'): return 'ft'
    if t == ((('S', ('S', tau[0][1])), ((('S', 'S'), 'S'), 'y')), tau[1]): return 'pt'
    if R5.show(t).startswith('S S S y'): return 'sx'
    if R5.show(t) == 'S (S (S S) (S S)) (S S S S) y': return 'pe'
    return 'co'


def select():
    t2 = json.load(open(os.path.join(SRC, 't2_certs_fixture.json')))['certs']
    ex = [json.loads(l) for f in ('t2d_tac.jsonl.certs.jsonl', 't2e_tac.jsonl.certs.jsonl')
          for l in open(os.path.join(SRC, f)) if l.strip()]
    ft = json.load(open(os.path.join(SRC, 'ft10_certs_fixture.json')))['certs']
    assert len(t2) == 51 and len(ex) == 3 and len(ft) == 8
    key = lambda e: (e['matches'], len(e['trans']), e['term'], e['pair'], e['side'])
    certs = []
    for fam in ('pt', 'co', 'pe', 'sx'):
        group = sorted((c for c in t2 if family(c) == fam), key=key)
        for k, c in enumerate(group, 1):
            certs.append(dict(c, name='%s%d' % (fam, k), group=fam, source='r74t2'))
    for k, c in enumerate(sorted(ex, key=key), 1):
        certs.append(dict(c, term=R5.show(R5.parse(c['term'])), name='ex%d' % k, group='ex', source='r74t2-extra'))
    for c in ft:
        if (c['pair'], c['side']) in FT10_TAKE:
            certs.append(dict(c, name='ft10', group='ft', source='r74ft10'))
    assert [sum(c['group'] == g for c in certs) for g in ('pt', 'co', 'pe', 'sx', 'ex')] == [8, 40, 1, 2, 3]
    for e in certs:
        e['pinned535'] = None
        if e['group'] != 'ft':
            paths, in_start, _ = witnesses(O.unflat(e))
            e['nv_paths'] = paths
            e['fresh'] = not in_start
    return certs


def build_fixture():
    certs = select()
    for e in certs:
        r = O.check(O.unflat(e))
        assert r['ok'], (e['name'], e['pair'], e['side'], r)
        assert r['matches'] == e['matches']
        assert r['runs_tau'] == (0 if e['group'] == 'ft' else 1), (e['name'], r['runs_tau'])
    prov = ('Stage 541 fixture: R74 (Stage 540) Task 2 one-sided certificates from the untracked '
            'probes/prototypes/stage540/t2_certs_fixture.json (51: 8 created-and-persistent pt, 40 created-once co, '
            '1 Pre*-element pe, 2 SX sx), t2d/t2e_tac.jsonl.certs.jsonl (3 extras ex) and ft10_certs_fixture.json '
            '(ft10 items: %s). Built by R73\'s tac engine, accepted by stage537_onesided.check and stage538/check.py. '
            'nv_paths: red1-index paths (TwinPropN.red1 order) from the pure filling to proper reducts containing '
            'tau_s (BFS cap %d, at most %d); fresh: tau_s not in the pure filling. Leaf S -> 0, y -> 1; trans flat '
            'q1, q2, q, ...' % (FT10_TAKE or 'none', NV_CAP, NV_MAX))
    return {'provenance': prov, 'certs': certs}


def load_fixture():
    return json.load(open(FIXTURE))


# ---------------- Lean emission ----------------
HEAD = '''-- generated by probes/stage541_onesided.py emit; do not edit by hand
--! # Stage 541: R74's Task 2 one-sided certificates pinned in the kernel, with non-vacuity (part %d of %d)
-- %s
-- Each certificate: an automaton for the **pure** filling `C[τ^{3-s}]` as a lookup table `T2_*` (`TwinPPA.tlit`) with
-- adjacency lists `O_*`, one `decide +kernel` per check — the table (`out_*`), (M) (`mem_*`), (C) (`closed_*`, split
-- by first argument state when large), no run state of `τ^s` in argument position (`arg_*`) or at the root
-- (`root_*`) —, `TwinPStar.oneOK` (`one_*`), and the separation `sep_*` by `TwinPStar.not_joinable_of_oneOK` (H₁) /
-- `…₂` (H₂), with `sepB_*` on `C45.back`. Non-vacuity [kernel]: `runs_*` (`τ^s` has a run state, never an argument
-- nor the root), `nv_*` (pairwise distinct proper reducts of the pure filling containing `τ^s`, never unapplied:
-- `TwinPropN.nv_of_nvB` on the paths `P_*`), `fresh_*` (`τ^s` is not a subterm of the pure filling).
-- Engine: R73's `tac`. Data: fixture `probes/stage541_onesided_fixture.json`.
-- The parts import each other in a chain, so that they are checked one after the other (memory).
%s

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace TwinPropNCerts

open C45 (GT Tm)
open TwinPP (at2 ofT sub GSub)
open TwinObstr (toY)
open TwinElim.Lit
'''


def label(c):
    return 'R73 `tac` (small-exact truncation completion), %s' % c['mode'].replace('tac ', '').replace('=', ' = ').replace(' K', ', K')


def emit_nv(c):
    nm, p, s = c['name'], c['pair'], c['side']
    tag = '%s_%s_%s' % (nm, p, s)
    _, _, nf, nb = O.sides_of(p, s)
    start = '(sub (ofT %s) (toY C0_%s))' % (nf, nm)
    paths = c['nv_paths']
    depth = max(len(q) for q in paths)
    L = ['/-- the paths (`TwinPropN.red1` indices) from the pure filling `C[%s]` to %d reducts containing `%s`. -/'
         % (nf, len(paths), nb),
         'def P_%s : List (List Nat) := [%s]\n' % (tag, ', '.join('[%s]' % ', '.join(map(str, q)) for q in paths)),
         '/-- **non-vacuity** [kernel]: %d pairwise distinct proper reducts of the pure filling `C[%s]` (depth ≤ %d) '
         'contain `%s`, none\nwith `%s` unapplied (the pinned witnesses: at most %d, BFS capped at %d terms — a lower '
         'bound, not a count). With `runs_*`,\nthe certificate\'s runs on these reducts use `%s`\'s run state (runs are '
         'compositional): the certificate is exercised beyond\nthe start term — a consequence, not a separate kernel '
         'lemma. -/'
         % (len(paths), nf, depth, nb, nb, NV_MAX, NV_CAP, nb),
         'theorem nv_%s : ∃ ws : List Tm, ws.length = %d ∧ ws.Nodup ∧ ∀ w ∈ ws, w ≠ %s ∧\n'
         '    GT.Steps %s w ∧ GSub (ofT %s) w ∧ ¬ TwinLemmaB.UOcc (ofT %s) w :=' % (tag, len(paths), start, start, nb, nb),
         '  TwinPropN.nv_of_nvB (ps := P_%s) (by decide +kernel)\n' % tag]
    if c['fresh']:
        L += ['/-- **fresh** [kernel]: `%s` is not a subterm of the pure filling `C[%s]` — it is created by a step. -/'
              % (nb, nf),
              'theorem fresh_%s : ¬ GSub (ofT %s) %s := TwinPropN.not_gsub_of (by decide +kernel)\n' % (tag, nb, start)]
    return L


def blocks(fx):
    """[(matches, lines)] — one block per term (its term definition and its certificates)."""
    certs = [O.unflat(e) for e in fx['certs']]
    out, seen = [], {}
    for c in certs:
        if c['name'] not in seen:
            seen[c['name']] = len(out)
            if c['group'] == 'ft':
                note = (' %s [kernel: `vac_*`].' % FAMILY_NOTE['ft'])
            else:
                note = (' R74 Task 2, %s. H-rejected and one-hole [kernel]; `τ_s` with one run state, never an argument '
                        'nor the root (`runs_*`), present in proper reducts (`nv_*`) [kernel].' % FAMILY_NOTE[c['group']])
            out.append([0, ['-- ### `%s`' % c['name']] + O.emit_term(c['name'], c['term'], note)])
        b = out[seen[c['name']]]
        b[0] += c['matches']
        b[1] += ['-- #### `%s` at %s, %s' % (c['name'], c['pair'], c['side'])]
        b[1] += O.emit_cert_body(c, label(c), None if c['group'] == 'ft' else M.runs_of(c))
        if c['group'] != 'ft':
            b[1] += emit_nv(c)
    return out


def emit_controls(fx):
    certs = [O.unflat(e) for e in fx['certs']]
    pt = [c for c in certs if c['group'] == 'pt'][0]
    L = ['-- ## Controls: mutated certificates are rejected by the check\n']
    d, i = M.ctl_drop(pt)
    for tag, c, doc in (('ctl_arg', M.ctl_arg(pt), 'the first persistent certificate (`%s` at %s, %s) with a transition '
                         '`(0, q, root)` added, `q` the run state of the forbidden side: (A) fails'
                         % (pt['name'], pt['pair'], pt['side'])),
                        ('ctl_drop', d, 'the first persistent certificate (`%s` at %s, %s) with transition #%d dropped: '
                         '(M) or (C) fails' % (pt['name'], pt['pair'], pt['side'], i))):
        _, _, nf, nb = O.sides_of(c['pair'], c['side'])
        L += A.emit_tab(tag, c, None, doc)[0]
        L += ['/-- **rejected** [kernel]: %s. -/' % doc,
              'theorem %s_rejected : TwinPStar.oneOK %d T2_%s (at2 [] O_%s) %d C0_%s %s %s = false := by decide +kernel\n'
              % (tag, c['nstates'], tag, tag, c['root'], c['name'], nb, nf)]
    _, _, nf, nb = O.sides_of(pt['pair'], pt['side'])
    L += ['/-- **control** [kernel]: the non-vacuity check rejects the start term as a witness (the empty path). -/',
          'theorem ctl_nv : TwinPropN.nvB (sub (ofT %s) (toY C0_%s)) (ofT %s) [[]] = false := by decide +kernel\n'
          % (nf, pt['name'], nb)]
    return L


def files(fx):
    groups, cur, acc = [], [], 0
    for m, lines in blocks(fx):
        if cur and acc + m > FILE_MATCHES:
            groups.append(cur); cur, acc = [], 0
        cur.append(lines); acc += m
    if cur: groups.append(cur)
    return groups


def out_path(k):
    return os.path.join(D.U, 'TwinPropNCerts%d.lean' % k)


def build(fx):
    groups = files(fx)
    n = len(groups)
    res = {}
    for k, g in enumerate(groups, 1):
        names = []
        for lines in g:
            names += [l.split('`')[1] for l in lines if l.startswith('-- #### ')]
        desc = '%d certificates: %s.' % (len(names), ', '.join('`%s`' % x for x in names))
        imp = ('import CombinatorCalculusPlayground.Universality.TwinPropN' if k == 1 else
               'import CombinatorCalculusPlayground.Universality.TwinPropNCerts%d' % (k - 1))
        L = [HEAD % (k, n, desc, imp)]
        for lines in g: L += lines
        if k == n: L += emit_controls(fx)
        L += ['end TwinPropNCerts\n']
        res[out_path(k)] = '\n'.join(L)
    return res


def run_checks(fx):
    res = {}
    for e in fx['certs']:
        c = O.unflat(e)
        r = O.check(c)
        r['ok'] = r['ok'] and r['runs_tau'] == (0 if e['group'] == 'ft' else 1)
        if e['group'] != 'ft':
            tf, tb, _, _ = O.sides_of(c['pair'], c['side'])
            start = O.fill(R5.parse(c['term']), R5.parse(tf))
            tau = R5.parse(tb)
            ws = [follow(start, q) for q in e['nv_paths']]
            r['nv'] = (len(ws) > 0 and all(w is not None and w != start and has_sub(tau, w) and not unapplied(tau, w)
                                           for w in ws) and len(set(ws)) == len(ws)
                       and e['fresh'] == (not has_sub(tau, start)))
            r['ok'] = r['ok'] and r['nv']
        res['%s_%s_%s' % (e['name'], e['pair'], e['side'])] = r
    certs = [O.unflat(e) for e in fx['certs']]
    pt = [c for c in certs if c['group'] == 'pt'][0]
    res['ctl_arg'] = {'ok': not O.check(M.ctl_arg(pt))['ok']}
    res['ctl_drop'] = {'ok': not O.check(M.ctl_drop(pt)[0])['ok']}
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
