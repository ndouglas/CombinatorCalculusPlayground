# Stage 535: product-free PP certificates (R71 Lemma M + Proposition A) pinned in the kernel — a Python checker and
# the emitter of the decide-checked Lean files `CombinatorCalculusPlayground/Universality/TwinPPACerts*.lean`.
#
# An A-certificate is a Stage 528 tree automaton (leaf S -> 0, leaf y -> 1, transitions (q1, q2, q)) with
#   (M) the C61 term (hole read as y) has a run into the root          (`TwinInv.memOK`);
#   (C) Stage 528's closure                                             (`TwinInv.closedOKG`);
#   (Y) the y-rule for both twin sides                                  (`TwinObstr.yRuleOK`);
#   (L) an M-labelling mu: mu 0 = 0, mu 1 = 1, mu q = M(mu a, mu b) on every transition (`TwinPPA.mlabOK`, CertAut's
#       40-state M), with the context H-rejected (`CertAut.Hacc (back t) = false`)  -- Lemma M: root not pure;
#   (A) no run state of tau1 (A1) or of tau2 (A2) is the argument of a transition (`TwinPPA.argFreeOK`)
#       -- Proposition A: no pair run into (root, root);
# and the fillers pass `TwinPP.sidesOK`. `TwinPPA.not_joinable_of_mlab` combines them: the twin fillings of the term
# are not joinable. No pair table is emitted.
# Data: the committed fixture probes/stage535_acert_fixture.json — the pinned subset of the 647 Stage 534 PP
# certificates (R71 §1.3: 619 Omega + the 28 never-examined N = 15 instances; untracked
# probes/prototypes/stage534/lefford_out/om697*.certs.jsonl), chosen by priority (the 28, the 11 all-four terms x
# P1-P4, then smallest first) up to the kernel budget; plus the controls (an A-violating and a non-M-labelled mutation
# of one pinned certificate, and an M-labelled completion of the H-accepted context `S S y S` at P3 with a pure root).
# CLI:  python3 probes/stage535_acert.py emit       (re-checks, then writes the Lean files)
#       python3 probes/stage535_acert.py check      (re-checks only; exit 1 on a failure)
#       python3 probes/stage535_acert.py fixture TOTAL CAP   (rebuilds the fixture: priority order, instances with more
#           than CAP redex matches skipped, up to TOTAL matches; data from $S534_OUT or
#           probes/prototypes/stage534/lefford_out, the H-accepted control from $S535_ACC or the old fixture)
import json, os, re, sys

import stage517_routecert as R5
import stage528_invcert as I
import stage530_defercert as D
import stage530_obstrcert as O

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, 'stage535_acert_fixture.json')
USAGE = 'usage: stage535_acert.py emit|check|fixture TOTAL CAP'
PAIR_TWINS = {p: (v[0], v[1]) for p, v in D.LEAN_PAIR.items()}
PAIRS = ['P1', 'P2', 'P3', 'P4']
S534 = os.environ.get('S534_OUT', os.path.join(HERE, 'prototypes', 'stage534', 'lefford_out'))
CERT_FILES = ['om697.jsonl.certs.jsonl', 'om697_phase2_laptop.jsonl.certs.jsonl', 'om697_phase2.jsonl.certs.jsonl']
BASE = os.path.join(D.U, 'TwinPPACerts.lean')


def load_fixture():
    return json.load(open(FIXTURE))


def pairs():
    return O.pairs()


# ---------------- CertAut's M (parsed from the Lean source) ----------------
def m_rows():
    src = open(os.path.join(D.U, 'CertAut.lean')).read()
    body = re.search(r'def mrows : List Nat := \[(.*?)\]', src, re.S).group(1)
    return [int(x) for x in re.findall(r'\d+', body)]


MROWS = m_rows()
MACC = int(re.search(r'def maccMask : Nat := (\d+)', open(os.path.join(D.U, 'CertAut.lean')).read()).group(1))


def md(a, b):
    """`CertAut.M.d` (`SAlg.ofRows 40 0 6 mrows`)."""
    return ((MROWS[a] if a < len(MROWS) else 0) >> (6 * b)) % 64


def mv(t):
    """`TwinPPA.mv`: S -> 0, y -> 1, app -> M."""
    if t == 'S': return 0
    if t == 'y': return 1
    return md(mv(t[0]), mv(t[1]))


def macc(m):
    return (MACC >> m) % 2 == 1


def one_y(t):
    """`TwinGK.oneYP`."""
    if t == 'S': return False
    if t == 'y': return True
    pure = lambda u: 'y' not in R5.show(u)
    return (one_y(t[0]) and pure(t[1])) or (pure(t[0]) and one_y(t[1]))


# ---------------- the checks (transcribing TwinPPA) ----------------
def mlabel(c):
    """the M-labelling forced by the runs (states reached from the leaves); None if the transitions contradict it or
    a state is unreached. Unreached states would be free; every certificate here reaches all its states."""
    mu = {0: 0, 1: 1}
    G = [[] for _ in range(c['nstates'])]
    for q1, q2, q in c['trans']: G[q1].append((q2, q))
    changed = True
    while changed:
        changed = False
        for q1, q2, q in c['trans']:
            if q1 in mu and q2 in mu:
                v = md(mu[q1], mu[q2])
                if q not in mu: mu[q] = v; changed = True
                elif mu[q] != v: return None
    if len(mu) != c['nstates']: return None
    return [mu[q] for q in range(c['nstates'])]


def mlab_ok(c, mu):
    return mu[0] == 0 and mu[1] == 1 and all(mu[q] == md(mu[a], mu[b]) for a, b, q in c['trans'])


def arg_free(c, side):
    """`TwinPPA.argFreeOK`: no run state of the side is the argument of a transition."""
    rs = I.run_states(I.index(c['trans']), R5.parse(side))
    return not any(b in rs for _, b, _ in c['trans'])


def pure_states(c):
    """the least pure state set (`TwinPPA.pureFixOK`'s P)."""
    P = {0}; changed = True
    while changed:
        changed = False
        for a, b, q in c['trans']:
            if a in P and b in P and q not in P: P.add(q); changed = True
    return P


def check(c, full=True):
    t = R5.parse(c['term'])
    t1, t2, _ = pairs()[c['pair']]
    out = I.index(c['trans'])
    r = {'mem': c['root'] in I.run_states(out, t)}
    if full:
        r['matches'], fails = I.closure(c['trans'])
        r['closure_failures'] = len(fails)
    r['y_matches'], r['y_failures'] = O.yrule(c['trans'], [R5.parse(t1), R5.parse(t2)])
    mu = mlabel(c)
    r['mlabel'] = mu is not None and mlab_ok(c, mu)
    r['root_mv'] = mu[c['root']] if mu else None
    r['mv_term'] = mv(t)
    r['h_rejected'] = not macc(mv(t)) and one_y(t)
    r['A1'], r['A2'] = arg_free(c, t1), arg_free(c, t2)
    r['root_pure'] = c['root'] in pure_states(c)
    r['sides'] = sides_ok(c['pair'])
    r['ok'] = (r['mem'] and r.get('closure_failures', 0) == 0 and r['y_failures'] == 0 and r['mlabel']
               and r['h_rejected'] and r['root_mv'] == r['mv_term'] and (r['A1'] or r['A2']) and not r['root_pure']
               and r['sides'])
    return r


def sides_ok(p):
    import stage532_ppcert as P
    return P.sides_ok(p)


# ---------------- the fixture ----------------
def read_tsv(fn):
    return [tuple(l.rstrip('\n').split('\t')[:2]) for l in open(os.path.join(os.path.dirname(S534), fn)) if l.strip()]


def priority(certs):
    """the 28 never-examined, then the all-four terms (all four pairs certified) x P1-P4, then smallest first."""
    key = lambda t, p: (R5.parse(t), p)
    never = {key(t, p) for t, p in read_tsv('never28.tsv')}
    all4 = read_tsv('all4.tsv')
    have = {key(c['term'], c['pair']) for c in certs}
    terms4 = []
    for t, _ in all4:
        if t not in terms4 and all(key(t, p) in have for p in PAIRS): terms4.append(t)
    a4 = {key(t, p) for t in terms4 for p in PAIRS}

    def rank(c):
        k = key(c['term'], c['pair'])
        return (0 if k in never else 1 if k in a4 else 2, len(c['trans']), c['term'], c['pair'])
    return sorted(certs, key=rank), never, a4


def names(certs):
    """term names: nvN for the 7 never-examined terms (never7.txt order), omN for the Omega terms (omega669.tsv order)."""
    nm = {}
    for i, l in enumerate(open(os.path.join(os.path.dirname(S534), 'never7.txt'))):
        if l.strip(): nm[R5.parse(l.strip())] = 'nv%d' % (len(nm) + 1)
    k = 0
    for t, _ in read_tsv('omega669.tsv'):
        if R5.parse(t) not in nm:
            k += 1; nm[R5.parse(t)] = 'om%d' % k
    return nm


def build_fixture(total, cap):
    """the pinned subset: priority order (the 28, the all-four terms x P1-P4, then smallest first); every one of the
    28, any other instance only up to `cap` redex matches; stop when the estimated cost (`est_seconds`) reaches
    `total` seconds."""
    certs = []
    for fn in CERT_FILES:
        for l in open(os.path.join(S534, fn)):
            c = json.loads(l)
            c['source'] = 'stage534/lefford_out/' + fn
            certs.append(c)
    assert len(certs) == 647, len(certs)
    order, never, a4 = priority(certs)
    nm = names(certs)
    sel = []; skipped = []; used = 0.0
    for c in order:
        k = (R5.parse(c['term']), c['pair'])
        cls = 'never28' if k in never else 'all4' if k in a4 else 'omega'
        m = sum(closure_work(c, table(c)[2])) if (cls == 'never28' or len(c['trans']) <= 3 * cap) else 10 ** 12
        e = {'name': nm[k[0]], 'term': c['term'], 'pair': c['pair'], 'K': c['K'], 'mode': c['mode'],
             'nstates': c['nstates'], 'root': c['root'], 'source': c['source'], 'class': cls, 'matches': m,
             'trans': [x for e3 in c['trans'] for x in e3]}
        if cls != 'never28' and m > cap:
            skipped.append('%s_%s (%s, %d transitions%s)' % (e['name'], c['pair'], cls, len(c['trans']),
                                                             ', %d matches' % m if m < 10 ** 12 else ''))
            continue
        if used + est_seconds(e) > total: break
        used += est_seconds(e)
        sel.append(e)
    prov = ('Stage 535 fixture: %d of the 647 Stage 534 PP certificates (R71 §1.3; files %s in '
            'probes/prototypes/stage534/lefford_out, untracked), in priority order — the 28 never-examined N = 15 '
            'instances, the 11 all-four terms x P1-P4, then the Omega instances smallest first — skipping instances other '
            'than the 28 with more than %d redex matches and stopping at %d estimated kernel seconds. Skipped before the '
            'stop: %s. Leaf S -> 0, y -> 1; trans is the flat list q1, q2, q, q1, ...; matches = redex matches of the '
            'closure check. Names: nvN = never7.txt row N, omN = the N-th Omega term of omega669.tsv. Control acc: an fc '
            'mode-5 K = 1 completion of the H-accepted context S S y S at P3 (probes/prototypes/stage534/fc), '
            'M-labelled with a pure root.' % (len(sel), ', '.join(CERT_FILES), cap, int(total), '; '.join(skipped) or 'none'))
    fx = {'provenance': prov, 'certs': sel}
    acc = os.environ.get('S535_ACC')
    if acc:
        a = json.load(open(acc)); a['pair'] = 'P3'; a['source'] = 'fc 1 2000000 30 "S S y S" P3 mode 5'
        fx['acc'] = [{k: a[k] for k in ('term', 'pair', 'K', 'mode', 'nstates', 'root', 'source')}
                     | {'trans': [x for e3 in a['trans'] for x in e3]}]
    elif os.path.exists(FIXTURE):
        fx['acc'] = load_fixture().get('acc', [])
    return fx


def unflat(e):
    c = dict(e)
    t = e['trans']
    c['trans'] = [t[i:i + 3] for i in range(0, len(t), 3)]
    return c


# ---------------- Lean emission ----------------
def gt_lit(t):
    S = D.Store()
    return S.to_lean(S.of_tuple(t), {})


def lean_chunks(xs, f, k=32):
    return '[\n  ' + ',\n  '.join('[' + ', '.join(f(x) for x in xs[i:i + k]) + ']' for i in range(0, len(xs), k)) + ']'


HEAD_BASE = '''-- generated by probes/stage535_acert.py emit; do not edit by hand
--! # Stage 535: product-free PP certificates — the C61 terms and the controls
-- `TwinPPA` (Lemma M + Proposition A) instances: the C61 terms of the pinned instances (`ctx_*`, H-rejected `*_rej`);
-- the per-instance separations are in `TwinPPACerts1.lean`, … .
-- Controls (all [kernel]): on a mutation of the first pinned certificate with one run state of each twin side put in
-- argument position, both Boolean (A) checks are false (`ctl_argFails`: the check rejects it; no pair run into the
-- root is claimed); a mutation with one transition whose target contradicts
-- the M-labelling fails `mlabT` for the original labelling and has no M-labelling at all (`ctl_noMlabel`: two trees of
-- different M value run into one state); an M-labelled completion of the **H-accepted** context `S S y S` at P3 (fc
-- mode 5, K = 1) passes the table, (M), (C), (Y), the M-labelling, (A₁) and (A₂) (`acc_*_checks`) but has a pure tree
-- in `L(root)` (`acc_*_pure`): H-rejection is what Lemma M uses.
-- Data: fixture `probes/stage535_acert_fixture.json`.
import CombinatorCalculusPlayground.Universality.TwinPPA
import CombinatorCalculusPlayground.Universality.TwinPPCerts

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace TwinPPACerts

open C45 (GT Tm)
open TwinPP (at2 ofT)
open TwinObstr (toY)
open TwinElim.Lit
'''


def file_head(k, prev, items):
    return '''-- generated by probes/stage535_acert.py emit; do not edit by hand
--! # Stage 535: product-free PP certificates, part %d [kernel]
-- %d instances (%s). Each: the automaton as a lookup table `T2_*` (`TwinPPA.tlit`) with its rows as adjacency lists
-- `O_*` and the M-labelling `MU_*`, and one `decide +kernel` per check — the table (`out_*`), (M), (C) in parts by first
-- argument state, (Y) for both twin sides, the M-labelling (`mlab_*`, Lemma M), (A₁) or (A₂) (`arg_*`, Proposition A);
-- `TwinPPA.not_joinable_of_tab` then gives the separation `sep_*` of the C61 term (defined, with its context and
-- H-rejection, in `TwinPPACerts.lean`). No pair table. Data: fixture `probes/stage535_acert_fixture.json`.
-- (The parts form %d import chains, so that `lake` checks at most %d heavy files at a time.)
import CombinatorCalculusPlayground.Universality.%s

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace TwinPPACerts

open C45 (GT Tm)
open TwinPP (at2 ofT)
open TwinObstr (toY)
''' % (k, len(items), ', '.join('`%s`' % t for t in items), CHAINS, CHAINS, prev)


def emit_term(nm, term):
    t = R5.parse(term)
    return ['/-- `%s` = `%s` (%d leaves). -/' % (nm, term, R5.size(t)),
            'def %s : Tm := %s\n' % (nm, D.lean_dot(t)),
            'def C0_%s : GT Nat := %s\n' % (nm, gt_lit(t)),
            'theorem ctx_%s : TwinEQ.toCtx C0_%s = C45.back %s := by decide\n' % (nm, nm, nm),
            '/-- `%s` is an H-rejected one-`Y` term [kernel]. -/' % nm,
            'theorem %s_rej : TwinGK.oneYP %s = true ∧ CertAut.Hacc (C45.back %s) = false := by decide +kernel\n'
            % (nm, nm, nm),
            'theorem %s_rejC : CertAut.Hacc (TwinEQ.toCtx C0_%s) = false := by rw [ctx_%s]; exact %s_rej.2\n'
            % (nm, nm, nm, nm)]


def table(c):
    """the targets of every (a, b), sorted: the `TwinPPA.tlit` rows and the adjacency lists `O a` (in `outT` order)."""
    T = {}
    for a, b, q in c['trans']: T.setdefault((a, b), set()).add(q)
    T = {k: sorted(v) for k, v in T.items()}
    n = c['nstates']
    O = [[] for _ in range(n)]
    for (a, b) in sorted(T):
        for q in T[(a, b)]: O[a].append((b, q))
    rows = []
    for a in range(n):
        bs = [b for (x, b) in T if x == a] if False else [e[0] for e in O[a]]
        m = (max(bs) + 1) if bs else 0
        rows.append([T.get((a, b), []) for b in range(m)])
    return rows, O, T


def closure_work(c, T):
    """redex matches per first argument state qa (the cost of `closeQa`)."""
    n = c['nstates']
    out = [[] for _ in range(n)]
    for (a, b), v in T.items():
        for q in v: out[a].append((b, q))
    w = [0] * n
    for qa in range(n):
        for r1 in T.get((0, qa), ()):
            for b, r2 in out[r1]: w[qa] += len(out[r2])
    return w


CLOSE_CHUNK = 15000   # redex matches per closure part (one `decide +kernel` each)


def close_parts(c, T):
    w = closure_work(c, T); n = c['nstates']
    parts = []; s0 = 0; acc = 0
    for qa in range(n):
        if acc and acc + w[qa] > CLOSE_CHUNK:
            parts.append((s0, qa - s0, acc)); s0 = qa; acc = 0
        acc += w[qa]
    parts.append((s0, n - s0, acc))
    return parts


def lean_row(r):
    """a row in chunks of 16, trailing empty entries of each chunk dropped (`getD` reads them as `[]`)."""
    out = []
    for k in range(0, len(r), 16):
        ch = r[k:k + 16]
        while ch and not ch[-1]: ch = ch[:-1]
        out.append('[' + ', '.join('[' + ', '.join(map(str, v)) + ']' for v in ch) + ']')
    return '[' + ', '.join(out) + ']'


def emit_tab(tag, c, mu, doc):
    rows, O, T = table(c)
    L = ['/-- `%s` (%s): %d states, %d transitions; the table `TwinPPA.tlit T2_%s` and its rows as adjacency lists `O_%s`. -/'
         % (tag, doc, c['nstates'], len(c['trans']), tag, tag),
         'noncomputable def T2_%s : List (List (List (List Nat))) := [\n  %s]\n' % (tag, ',\n  '.join(lean_row(r) for r in rows)),
         'noncomputable def O_%s : List (List (List (Nat × Nat))) := %s\n'
         % (tag, lean_chunks(O, lambda g: '[' + ', '.join('(%d, %d)' % e for e in g) + ']'))]
    if mu is not None:
        L += ['/-- the M-labelling of `%s` (forced by the runs; chunks of 32, lookup `at2 0`). -/' % tag,
              'noncomputable def MU_%s : List (List Nat) := %s\n' % (tag, lean_chunks(mu, str))]
    return L, T


def a_side(c):
    t1, t2, _ = pairs()[c['pair']]
    return 1 if arg_free(c, t1) else 2


def emit_cert(c):
    nm, p = c['name'], c['pair']
    tag = '%s_%s' % (nm, p)
    t1n, t2n = PAIR_TWINS[p]
    mu = mlabel(c)
    assert mu is not None
    n = c['nstates']; T_ = '(TwinPPA.tlit T2_%s)' % tag; O_ = '(at2 [] O_%s)' % tag
    side = a_side(c)
    L, T = emit_tab(tag, c, mu, '%s, mode %d, K = %d, `%s`' % (c['class'], c['mode'], c['K'], c['source'].split('/')[-1]))
    parts = close_parts(c, T)
    L += ['theorem n_%s : 2 ≤ %d := by decide\n' % (tag, n),
          '/-- the adjacency lists are the table rows, targets are states [kernel]. -/',
          'theorem out_%s : TwinPPA.outOK %d T2_%s %s = true := by decide +kernel\n' % (tag, n, tag, O_),
          '/-- (M) [kernel]. -/',
          'theorem mem_%s : (TwinPPA.runsT %s (toY C0_%s)).contains %d = true := by decide +kernel\n' % (tag, T_, nm, c['root']),
          'theorem range_%s : List.range %d = %s := by decide +kernel\n'
          % (tag, n, ' ++ '.join('List.range\' %d %d' % e[:2] for e in parts))]
    for i, (s0, k, wk) in enumerate(parts):
        L += ['/-- (C) for the first argument states %d–%d, %d redex matches [kernel]. -/' % (s0, s0 + k - 1, wk),
              'theorem cl%d_%s : TwinPPA.closedT %s %s (List.range\' %d %d) = true := by decide +kernel\n'
              % (i, tag, T_, O_, s0, k)]
    L += ['/-- (C) [kernel]. -/',
          'theorem closed_%s : TwinPPA.closedT %s %s (List.range %d) = true := by' % (tag, T_, O_, n),
          '  rw [range_%s]' % tag,
          ('  simp only [TwinPPA.closedT_append, %s, Bool.and_self]\n' % ', '.join('cl%d_%s' % (i, tag) for i in range(len(parts)))
           if len(parts) > 1 else '  exact cl0_%s\n' % tag),
          '/-- (Y) for both twin sides [kernel]. -/',
          'theorem y1_%s : TwinPPA.yRuleT %s %s (ofT %s) = true := by decide +kernel\n' % (tag, T_, O_, t1n),
          'theorem y2_%s : TwinPPA.yRuleT %s %s (ofT %s) = true := by decide +kernel\n' % (tag, T_, O_, t2n),
          '/-- the M-labelling (Lemma M; root value %d, rejecting) [kernel]. -/' % mu[c['root']],
          'theorem mlab_%s : TwinPPA.mlabT %d %s (at2 0 MU_%s) = true := by decide +kernel\n' % (tag, n, O_, tag),
          '/-- (A%s): no run state of τ%s is an argument (Proposition A) [kernel]. -/' % ('₁₂'[side - 1], '¹²'[side - 1]),
          'theorem arg_%s : (TwinPPA.argFreeT %d %s (ofT %s) || TwinPPA.argFreeT %d %s (ofT %s)) = true := by decide +kernel\n'
          % (tag, n, T_, t1n, n, T_, t2n),
          '/-- **`%s` is separated for %s** [kernel] (Lemma M + Proposition A; no pair table): the twin fillings of\n'
          '`back %s` are not joinable. -/' % (nm, p, nm),
          'theorem sep_%s : ¬ Joinable (fill (C45.back %s) %s) (fill (C45.back %s) %s) := by' % (tag, nm, t1n, nm, t2n),
          '  rw [← ctx_%s]' % nm,
          '  exact TwinPPA.not_joinable_of_tab TwinPPCerts.sides_%s n_%s out_%s mem_%s closed_%s y1_%s y2_%s mlab_%s %s_rejC arg_%s\n'
          % (p, tag, tag, tag, tag, tag, tag, tag, nm, tag)]
    return L


def file_of(k):
    return os.path.join(D.U, 'TwinPPACerts%d.lean' % k)


def mutants(c):
    """the controls' mutations of one certificate: (A) violated for both sides; one transition breaking the
    M-labelling (target a state whose label differs from M of its sources)."""
    t1, t2, _ = pairs()[c['pair']]
    out = I.index(c['trans'])
    p1 = min(I.run_states(out, R5.parse(t1))); p2 = min(I.run_states(out, R5.parse(t2)))
    nq = c['nstates']
    argbad = dict(c, nstates=nq + 1, trans=c['trans'] + [[0, p1, nq], [0, p2, nq]])
    mu = mlabel(c)
    q = next(q for q in range(2, nq) if mu[q] != md(0, 0))
    mbad = dict(c, trans=c['trans'] + [[0, 0, q]])
    return argbad, mbad, q


def witness(c, q):
    """a smallest tree with a run into q (leaves S, y)."""
    W = {0: 'S', 1: 'y'}
    changed = True
    while changed and q not in W:
        changed = False
        for a, b, r in sorted(c['trans'], key=lambda e: (R5.size(W[e[0]]) + R5.size(W[e[1]])
                                                       if e[0] in W and e[1] in W else 10 ** 9)):
            if a in W and b in W and r not in W:
                W[r] = (W[a], W[b]); changed = True
                break
    return W[q]


def pure_witness(c, q):
    W = {0: 'S'}
    changed = True
    while changed and q not in W:
        changed = False
        for a, b, r in sorted(c['trans'], key=lambda e: (R5.size(W[e[0]]) + R5.size(W[e[1]])
                                                       if e[0] in W and e[1] in W else 10 ** 9)):
            if a in W and b in W and r not in W:
                W[r] = (W[a], W[b]); changed = True
                break
    return W.get(q)


def tab_names(tag, n):
    return '(TwinPPA.tlit T2_%s)' % tag, '(at2 [] O_%s)' % tag


def emit_controls(fx):
    c = unflat(fx['certs'][0])
    nm, p = c['name'], c['pair']
    t1n, t2n = PAIR_TWINS[p]
    argbad, mbad, q = mutants(c)
    tw = witness(c, q)
    L = ['-- ## Controls\n', '-- mutations of the first pinned certificate, `%s_%s`\n' % (nm, p)]
    n = argbad['nstates']; T_, O_ = tab_names('ctlA', n)
    L += emit_tab('ctlA', argbad, None, 'mutation of `%s_%s`: transitions `(0, p₁, %d)`, `(0, p₂, %d)` added, `p_s` a run '
                  'state of τ^s' % (nm, p, n - 1, n - 1))[0]
    L += ['/-- **the (A) check rejects an automaton violating (A₁) and (A₂)** [kernel]: its table is well formed and both\n'
          'Boolean (A) checks are false (a check-level control: no pair run into the root is claimed). -/',
          'theorem ctl_argFails : TwinPPA.outOK %d T2_ctlA %s = true ∧ TwinPPA.argFreeT %d %s (ofT %s) = false ∧' % (n, O_, n, T_, t1n),
          '    TwinPPA.argFreeT %d %s (ofT %s) = false := by decide +kernel\n' % (n, T_, t2n)]
    mu = mlabel(c)
    n = mbad['nstates']; T_, O_ = tab_names('ctlM', n)
    L += emit_tab('ctlM', mbad, mu, 'mutation of `%s_%s`: transition `(0, 0, %d)` added; M(0, 0) = %d, label of %d = %d'
                  % (nm, p, q, md(0, 0), q, mu[q]))[0]
    L += ['/-- **a non-M-labelled automaton fails the M check** [kernel]: the original labelling fails `mlabT` on the\n'
          'mutation, and no labelling exists — `S S` and `%s` (M values %d, %d) both run into state %d. -/'
          % (R5.show(tw), md(0, 0), mv(tw), q),
          'theorem ctl_mlabFails : TwinPPA.outOK %d T2_ctlM %s = true ∧ TwinPPA.mlabT %d %s (at2 0 MU_ctlM) = false := by decide +kernel\n'
          % (n, O_, n, O_),
          'theorem ctl_runs : (TwinPPA.runsT %s (.app .S .S)).contains %d = true ∧' % (T_, q),
          '    (TwinPPA.runsT %s (%s)).contains %d = true := by decide +kernel\n' % (T_, D.lean_dot(tw), q),
          'theorem ctl_noMlabel (μ : Nat → Nat) : ¬ TwinPPA.MLabel (TwinPPA.toTrans %d %s) μ :=' % (n, T_),
          '  have ho : TwinPPA.AdjOK %d %s %s := fun ha => TwinPPA.adj_of_outOK ctl_mlabFails.1 ha' % (n, T_, O_),
          '  TwinPPA.not_mlabel_of_runs (TwinPPA.runs_of_runsT (by decide) ho (List.contains_iff_mem.mp ctl_runs.1))',
          '    (TwinPPA.runs_of_runsT (by decide) ho (List.contains_iff_mem.mp ctl_runs.2)) (by decide) μ\n']
    for a in fx.get('acc', []):
        a = unflat(a)
        tag = 'acc_' + re.sub(r'\W', '', a['term'].replace(' ', ''))
        t = R5.parse(a['term'])
        pt = pure_witness(a, a['root'])
        amu = mlabel(a)
        u1, u2 = PAIR_TWINS[a['pair']]
        n = a['nstates']; T_, O_ = tab_names(tag, n)
        L += ['/-- H-accepted control `%s` (%s). -/' % (a['term'], a['pair']),
              'def %s : Tm := %s\n' % (tag, D.lean_dot(t)),
              'def C0_%s : GT Nat := %s\n' % (tag, gt_lit(t)),
              'theorem %s_acc : CertAut.Hacc (TwinEQ.toCtx C0_%s) = true := by decide +kernel\n' % (tag, tag)]
        L += emit_tab(tag, a, amu, '%s, fc mode %d, K = %d' % (a['source'], a['mode'], a['K']))[0]
        L += ['/-- the H-accepted control passes every other check [kernel]: the table, (M), (C), (Y) for both sides,\n'
              'the M-labelling, (A₁) and (A₂) … -/',
              'theorem %s_checks : TwinPPA.outOK %d T2_%s %s = true ∧' % (tag, n, tag, O_),
              '    (TwinPPA.runsT %s (toY C0_%s)).contains %d = true ∧ TwinPPA.closedT %s %s (List.range %d) = true ∧'
              % (T_, tag, a['root'], T_, O_, n),
              '    TwinPPA.yRuleT %s %s (ofT %s) = true ∧ TwinPPA.yRuleT %s %s (ofT %s) = true ∧' % (T_, O_, u1, T_, O_, u2),
              '    TwinPPA.mlabT %d %s (at2 0 MU_%s) = true ∧' % (n, O_, tag),
              '    TwinPPA.argFreeT %d %s (ofT %s) = true ∧ TwinPPA.argFreeT %d %s (ofT %s) = true := by decide +kernel\n'
              % (n, T_, u1, n, T_, u2),
              '/-- … but the pure term `%s` is in `L(root)`: the root is not pure-free (H-rejection is what Lemma M\n'
              'uses) [kernel]. -/' % R5.show(pt),
              'theorem %s_pure : ¬ TwinPPA.PureFree (TwinPPA.toTrans %d %s) %d := fun h =>' % (tag, n, T_, a['root']),
              '  h (t := %s) rfl (TwinPPA.runs_of_runsT (by decide) (fun ha => TwinPPA.adj_of_outOK %s_checks.1 ha)' % (D.lean_dot(pt), tag),
              '    (List.contains_iff_mem.mp (by decide +kernel : (TwinPPA.runsT %s (%s)).contains %d = true)))\n'
              % (T_, D.lean_dot(pt), a['root'])]
    return L


CHAINS = 2            # independent import chains (lake checks them in parallel)
FILE_SECONDS = 90.0   # estimated seconds per file


def est_seconds(e):
    """the cost model measured in Stage 535 (laptop): ≈ 0.29 ms per redex match of the closure check + ≈ 1.8 ms per
    transition (table, M-labelling, (A), data) + 1 s per instance."""
    return 0.00029 * e['matches'] + 0.0018 * (len(e['trans']) // 3) + 1.0


def parts(fx):
    """certificates in fixture order, cut into files of at most FILE_SECONDS estimated (at least one each)."""
    out = [[]]; tot = 0.0
    for e in fx['certs']:
        s = est_seconds(e)
        if out[-1] and tot + s > FILE_SECONDS: out.append([]); tot = 0.0
        out[-1].append(e); tot += s
    return [p for p in out if p]


def module_of(k):
    return 'TwinPPACerts%d' % k


def build(fx):
    out = {}
    L = [HEAD_BASE]
    seen = set()
    L.append('-- ## The C61 terms (one-`Y`, H-rejected) of the pinned instances\n')
    for e in fx['certs']:
        if e['name'] not in seen:
            L += emit_term(e['name'], e['term']); seen.add(e['name'])
    L += emit_controls(fx) + ['end TwinPPACerts\n']
    out[BASE] = '\n'.join(L)
    for k, part in enumerate(parts(fx), 1):
        prev = 'TwinPPACerts' if k <= CHAINS else module_of(k - CHAINS)
        L = [file_head(k, prev, ['%s_%s' % (e['name'], e['pair']) for e in part])]
        for e in part: L += emit_cert(unflat(e))
        L.append('end TwinPPACerts\n')
        out[file_of(k)] = '\n'.join(L)
    return out


def run_checks(fx, full=True):
    res = {}
    for e in fx['certs']:
        res['%s_%s' % (e['name'], e['pair'])] = check(unflat(e), full)
    c = unflat(fx['certs'][0])
    argbad, mbad, q = mutants(c)
    t1, t2, _ = pairs()[c['pair']]
    res['ctlA'] = {'ok': not arg_free(argbad, t1) and not arg_free(argbad, t2)}
    res['ctlM'] = {'ok': mlabel(mbad) is None and not mlab_ok(mbad, mlabel(c) + [0] * 0)}
    for a in fx.get('acc', []):
        a = unflat(a)
        r = check(dict(a, name='acc'), full)
        res['acc:' + a['term']] = dict(r, ok=r['mem'] and r.get('closure_failures', 0) == 0 and r['y_failures'] == 0
                                        and r['mlabel'] and r['A1'] and r['A2'] and r['root_pure']
                                        and macc(r['mv_term']))
    return res


def main(argv):
    if len(argv) < 2 or argv[1] not in ('emit', 'check', 'fixture'): print(USAGE); return 2
    if argv[1] == 'fixture':
        fx = build_fixture(float(argv[2]), int(argv[3]))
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
