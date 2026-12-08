# Stage 452: the committed test sets for C36-GF / DESC-GF (promoted from Q19's scratch generators,
# probes/prototypes/stage452/gen.py, gen2.py, gen3.py, gen4.py, gen5.py; docs/rta97-q19-recon-2026-12-06.md).
#
# Every row is a pair (t, u) whose NON-convertibility comes from kernel-checked Lean, never from DESC-GF. The label
# (third column of the stage447_sep set format `t | u | label`) is `<family>:<params>:<lemmas> [<class>]`:
#   <lemmas>  the Lean declarations used, joined by '+', each optionally with its instance in parentheses;
#   <class>   'kernel'      = ONE kernel-checked theorem applied to the exact pair;
#             'kernel+comp' = kernel-checked lemmas composed on paper (the composition, 2-3 lines, is not formalised).
# Python <-> Lean term identity is by construction (the same definitions as SClass / Sawtooth2 / Twins / TreeAut).
#
# * Engine family (Theorem S', `Sawtooth2.saw2_no_recurrence hR hS s0 n p hp`, generic in s0, n, p >= 1):
#   saw2E y (saw2St s0 n) vs saw2E y (saw2St s0 (n + p)), saw2E y (j, b) = saw2F (j+1) b y, for EVERY y with a kernel
#   pair of instances hR : Layer2Round y l q, hS : Layer2Slots y l q in CombinatorCalculusPlayground/Universality.
#   `kernel_ys()` finds them by scanning the Lean sources for `theorem NAME : Layer2Slots Y ...` and the matching
#   `(def|theorem) NAME : Layer2Round Y ...`, and parses `def Y : Term := ...` (app / S / saw2c syntax, one line).
#   Both sides are NoHnf (saw2F_noHnf hR). Label: `K-recur:Y;s0=(1,1);n=N;p=P;j.b~j'.b':saw2_no_recurrence(R,S)
#   [kernel]`.
# * Regression family (the 1,262 argument-difference rows of Q19, in Q19's order: q19 282, q19n 812, q19d 60, q19i 108):
#   twin exposure, twin sawtooth, candidate 1, F-head peels, mid-spine, nested peels, native-NF peels, deep
#   differences, hard inner pairs. All separated by DESC-GF at round <= 2 in Q19.
#
# CLI (from probes/):
#   python3 stage452_sets.py write engine   prototypes/stage452/engine.txt    (84 y x n <= 4 x p <= 3 = 1,260 rows)
#   python3 stage452_sets.py write regress  prototypes/stage452/regress.txt   (1,262 rows)
#   python3 stage452_sets.py write engine-ext prototypes/stage452/engine_ext.txt (84 y x n = 5..10 x p <= 3 = 1,512
#                                                    rows; Stage 452 Task 2: with engine.txt, n <= 10, b <= 4)
import os
import re
import sys
from typing import NamedTuple

import stage447_sep as P

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')

S = P.S
app, show, parse = P.app, P.show, P.parse
SS = app(S, S)
c = app(S, SS, SS)                                   # SClass.c = Sawtooth2.saw2c = S (S S) (S S)


def T(n, x):                                         # tower: (S S)^n x
    for _ in range(n):
        x = app(SS, x)
    return x


def F(j, b):                                         # SClass.F j b = T_j c (T_{b+1} c) S
    return app(T(j, c), T(b + 1, c), S)


def saw2F(j, b, y):                                  # Sawtooth2.saw2F
    return app(T(j, c), T(b + 1, c), y)


def cSF(j, b):                                       # SClass: NoHnf (c S (F j b))  [noHnf_cSF]
    return app(c, S, F(j, b))


TW1 = parse('S (S (S S) S) (S S S)')                 # Twins.twin1
TW2 = parse('S (S S (S S S)) (S (S S S) S)')         # Twins.twin2


def X(i, Z):                                         # TwinSep: twin_i (S S twin_i) Z
    tw = TW1 if i == 1 else TW2
    return app(tw, app(SS, tw), Z)


def C0(h):                                           # TreeAut.C0 = S S S (S (S (S []))) (S (S S))
    return app(S, S, S, app(S, app(S, app(S, h))), app(S, SS))


# --- the engine family ------------------------------------------------------------------------------------------------
class KernelY(NamedTuple):
    name: str
    term: object
    round: str                                       # the Layer2Round instance
    slots: str                                       # the Layer2Slots theorem
    file: str
    l: str                                           # the instances' common item function, as Lean text
    q: int                                           # ... and their common q


def lean_term(s):
    """a Lean `app (app S S) S`-syntax Term (atoms S and saw2c) as a stage447 term"""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0

    def atom():
        nonlocal pos
        tk = toks[pos]
        pos += 1
        if tk == 'S':
            return S
        if tk == 'saw2c':
            return c
        if tk == '(':
            x = expr()
            if toks[pos] != ')':
                raise ValueError('expected ) in %r' % s)
            pos += 1
            return x
        raise ValueError('unknown token %r in %r' % (tk, s))

    def expr():
        nonlocal pos
        if toks[pos] == 'app':
            pos += 1
            f = atom()
            return (f, atom())
        return atom()
    t = expr()
    if pos != len(toks):
        raise ValueError('trailing tokens in %r' % s)
    return t


LQ = r"(\(lOf \w+\)|\w+) (\d+)\b"                   # an instance's trailing `l q`: `(lOf yNNl) 3` or `holdL 3`
# generated files that RE-DERIVE instances of existing kernel y (Stage 464: `<y>_slots` from `<y>_shiftAll`); they add
# no kernel y, and scanning them would report each such y twice
DERIVED_FILES = ('PhaseAll.lean',)


def kernel_ys(lean_dir=LEAN_DIR):
    """every y with a kernel Layer2Slots theorem and its Layer2Round instance, sorted by name"""
    srcs = {f: open(os.path.join(lean_dir, f)).read() for f in sorted(os.listdir(lean_dir))
            if f.endswith('.lean') and f not in DERIVED_FILES}
    terms, rounds, slots = {}, {}, {}
    for f, src in srcs.items():
        for m in re.finditer(r"^def (\w+) : Term := (.*)$", src, re.M):
            if m.group(1) in terms:
                raise ValueError('duplicate def %s : Term in %s and %s' % (m.group(1), terms[m.group(1)][1], f))
            terms[m.group(1)] = (m.group(2).strip(), f)
        # the instance's trailing arguments `l q` (Theorem S' needs hR, hS at the SAME l and q)
        for m in re.finditer(r"^(?:def|theorem) (\w+) : Layer2Round (\w+) " + LQ, src, re.M):
            rounds.setdefault(m.group(2), []).append((m.group(1), m.group(3), int(m.group(4))))
        for m in re.finditer(r"^theorem (\w+) : Layer2Slots (\w+) " + LQ, src, re.M):
            slots.setdefault(m.group(2), []).append((m.group(1), f, m.group(3), int(m.group(4))))
    out = []
    for y, ss in slots.items():
        if len(ss) != 1 or len(rounds.get(y, ())) != 1 or y not in terms:
            raise ValueError('y %s: %d Slots, %d Round, def %s' % (y, len(ss), len(rounds.get(y, ())), y in terms))
        (rn, rl, rq), (sn, _, sl, sq) = rounds[y][0], ss[0]
        if (rl, rq) != (sl, sq):
            raise ValueError('y %s: Layer2Round %s at (%s, %d) but Layer2Slots %s at (%s, %d)' % (y, rn, rl, rq, sn, sl, sq))
        out.append(KernelY(y, lean_term(terms[y][0]), rn, sn, terms[y][1], rl, rq))
    return sorted(out, key=lambda k: k.name)


def st_next(s):                                      # Sawtooth2.saw2Next
    j, b = s
    return (j - 1, b) if j > 0 else (b + 1, b + 1)


def st(s0, n):                                       # Sawtooth2.saw2St s0 n
    for _ in range(n):
        s0 = st_next(s0)
    return s0


def saw2E(y, s):                                     # Sawtooth2.saw2E y (j, b) = saw2F (j+1) b y
    return saw2F(s[0] + 1, s[1], y)


def engine_rows(ys=None, s0=(1, 1), ns=range(5), ps=(1, 2, 3)):
    """(t, u, label) for saw2E y (saw2St s0 n) vs saw2E y (saw2St s0 (n + p)), every kernel y (or the given KernelYs)"""
    out = []
    for k in (kernel_ys() if ys is None else ys):
        for n in ns:
            for p in ps:
                if p < 1:
                    raise ValueError('p >= 1 (Theorem S\')')
                a, b = st(s0, n), st(s0, n + p)
                out.append((saw2E(k.term, a), saw2E(k.term, b),
                            'K-recur:%s;s0=(%d,%d);n=%d;p=%d;%d.%d~%d.%d:saw2_no_recurrence(%s,%s) [kernel]'
                            % (k.name, s0[0], s0[1], n, p, a[0], a[1], b[0], b[1], k.round, k.slots)))
    return out


# --- the regression family (Q19 gen.py, gen2.py, gen3.py, gen5.py) ----------------------------------------------------
JA = 'joinable_apps_of_noHnf'                        # ItemGrowth: equal-length applications of NoHnf heads
J1 = 'joinable_app_iff_of_noHnf'                     # InfSpine: E c ~ F d <-> E ~ F /\ c ~ d for NoHnf E, F
NF = 'joinable_iff_nf_eq'                            # Reachability: distinct normal forms are not joinable
EX = 'expose_not_joinable'                           # TwinSep
XN = 'eKind_sound(twinX)'                            # Certificates: NoHnf of twin_i (S S twin_i) Z
ZPOOL = [('S', S), ('SS', SS), ('SSS', app(S, S, S)), ('S(SS)', app(S, SS)), ('tw1', TW1), ('tw2', TW2),
         ('cSF00', cSF(0, 0)), ('blow', parse('S (S (S S S) (S S)) S'))]
APOOL = [('S', S), ('SS', SS), ('tw1', TW1), ('cSF00', cSF(0, 0))]
NFPAIRS = [('tw', TW1, TW2), ('S~SS', S, SS), ('SSS~S(SS)', app(S, S, S), app(S, SS)), ('SS~S(SS)', SS, app(S, SS))]
INNER_WHY = {'nf': NF, 'expose': EX + '+' + XN, 'twin_ctx': 'twin_ctx_not_joinable+twin_ctx_noHnf'}


def _lab(family, params, lemmas, cls):
    return '%s:%s:%s [%s]' % (family, params, '+'.join(lemmas), cls)


def _rows_q19():
    out = []
    for n1, z1 in ZPOOL:                              # A: expose_not_joinable, all K-free Z1, Z2
        for n2, z2 in ZPOOL:
            out.append((X(1, z1), X(2, z2), _lab('A-expose', '%s,%s' % (n1, n2), [EX], 'kernel')))
    for n, z in ZPOOL[:4] + ZPOOL[6:7]:               # B: equal-length applications of the exposure pair
        for na, a in APOOL:
            for nb, b in APOOL:
                if (na, nb) in (('S', 'S'), ('tw1', 'S'), ('cSF00', 'cSF00'), ('S', 'tw1')):
                    out.append((app(X(1, z), a), app(X(2, z), b),
                                _lab('B-expose-app', '%s;%s,%s' % (n, na, nb), [EX, XN, JA], 'kernel+comp')))
        out.append((app(X(1, z), S, SS), app(X(2, z), SS, S),
                    _lab('B-expose-app2', '%s;S SS,SS S' % n, [EX, XN, JA], 'kernel+comp')))
    for j in range(4):                                # C: saw2F_twin_sep, all j, b
        for b in range(5):
            out.append((saw2F(j, b, TW1), saw2F(j, b, TW2), _lab('C-saw2F', '%d,%d' % (j, b), ['saw2F_twin_sep'],
                                                                  'kernel')))
    for j, b in ((0, 1), (1, 1), (2, 2)):
        for na, a in APOOL:
            out.append((app(saw2F(j, b, TW1), a), app(saw2F(j, b, TW2), a),
                        _lab('C-saw2F-app', '%d,%d;%s' % (j, b, na),
                             ['saw2F_twin_sep', 'saw2F_noHnf(twinR1)', JA], 'kernel+comp')))
    out.append((C0(TW1), C0(TW2), _lab('D-cand1', '', ['twin_ctx_not_joinable'], 'kernel')))
    for na, a in APOOL:                               # D: candidate 1 and equal-length applications
        for nb, b in APOOL:
            out.append((app(C0(TW1), a), app(C0(TW2), b),
                        _lab('D-cand1-app', '%s,%s' % (na, nb), ['twin_ctx_not_joinable', 'twin_ctx_noHnf', JA],
                             'kernel+comp')))
    inner = [(n, x, y, 'nf') for n, x, y in NFPAIRS] + [('X(S)', X(1, S), X(2, S), 'expose'),
                                                       ('cand1', C0(TW1), C0(TW2), 'twin_ctx')]
    for (j, b, j2, b2) in ((0, 0, 0, 0), (0, 1, 0, 1), (1, 2, 1, 2), (0, 1, 2, 0)):   # E: peels under F-heads
        for nr, r in (('S', S), ('tw1', TW1), ('cSF00', cSF(0, 0))):
            for n, x, y, why in inner:
                out.append((app(F(j, b), r, x), app(F(j2, b2), r, y),
                            _lab('E-Fpeel', '%d,%d/%d,%d;%s;%s' % (j, b, j2, b2, nr, n),
                                 ['noHnf_F_apps', J1, INNER_WHY[why]], 'kernel+comp')))
        for n, x, y, why in inner:
            out.append((app(F(j, b), x, x), app(F(j2, b2), y, y),
                        _lab('E-Fpeel-dup', '%d,%d/%d,%d;%s' % (j, b, j2, b2, n),
                             ['noHnf_F_apps', J1, INNER_WHY[why]], 'kernel+comp')))
    for (j, b) in ((0, 0), (1, 1)):                    # F: a non-last position under c S (F j b)
        for n, x, y, why in inner:
            for na, a in APOOL[:3]:
                out.append((app(cSF(j, b), x, a), app(cSF(j, b), y, a),
                            _lab('F-cSF-mid', '%d,%d;%s;%s' % (j, b, n, na), ['noHnf_cSF', JA, INNER_WHY[why]],
                                 'kernel+comp')))
    H = app(F(0, 1), S)                                # G: nested peels, H = F 0 1 S
    for n, x, y, why in inner:
        out.append((app(H, app(H, x)), app(H, app(H, y)),
                    _lab('G-nest2', n, ['noHnf_F_apps', J1, INNER_WHY[why]], 'kernel+comp')))
        out.append((app(H, app(cSF(0, 0), app(H, x))), app(H, app(cSF(0, 0), app(H, y))),
                    _lab('G-nest3', n, ['noHnf_F_apps', 'noHnf_cSF', J1, INNER_WHY[why]], 'kernel+comp')))
    seen, rows = set(), []                             # Q19 dropped duplicate and equal pairs, keeping the first
    for t, u, lab in out:
        k = (show(t), show(u))
        if k in seen or t == u:
            continue
        seen.add(k)
        rows.append((t, u, lab))
    return rows


def nfs(maxleaves):
    """all normal forms <= maxleaves leaves, by size (Q19 gen2's order)"""
    by = {1: [S]}
    for n in range(2, maxleaves + 1):
        by[n] = [app(a, b) for k in range(1, n) for a in by[k] for b in by[n - k] if P.is_nf(app(a, b))]
    return [t for n in sorted(by) for t in by[n]]


def _heads_n():
    return ([('F%d%d·%s' % (j, b, rn), app(F(j, b), r), 'noHnf_F_apps') for j in range(3) for b in range(3)
             for rn, r in (('S', S), ('SS', SS))]
            + [('cSF%d%d' % (j, b), cSF(j, b), 'noHnf_cSF') for j in range(2) for b in range(2)]
            + [('saw2F%d%d·tw1' % (j, b), saw2F(j, b, TW1), 'saw2F_noHnf(twinR1)') for j in range(2)
               for b in range(2)]
            + [('X1(S)', X(1, S), XN), ('X1(SS)', X(1, SS), XN), ('cand1', C0(TW1), 'twin_ctx_noHnf')])


def _rows_q19n():
    N = nfs(4)
    out = []
    for hn, E, lem in _heads_n():
        for i, x in enumerate(N):
            for y in N[i + 1:]:
                out.append((app(E, x), app(E, y),
                            _lab('N-peel', '%s;%s~%s' % (hn, show(x).replace(' ', '_'), show(y).replace(' ', '_')),
                                 [lem, J1, NF], 'kernel+comp')))
    return out


def _R(n, x):                                         # right-nested S (S (... x))
    for _ in range(n):
        x = app(S, x)
    return x


def _rows_q19d():
    heads = [('F00·S', app(F(0, 0), S), 'noHnf_F_apps'), ('cSF00', cSF(0, 0), 'noHnf_cSF'),
             ('saw2F00·tw1', saw2F(0, 0, TW1), 'saw2F_noHnf(twinR1)'), ('X1(S)', X(1, S), XN),
             ('cand1', C0(TW1), 'twin_ctx_noHnf')]
    pairs = [('T%d' % n, T(n, S), T(n, SS)) for n in range(1, 7)] + [('R%d' % n, _R(n, S), _R(n, SS))
                                                                     for n in range(1, 7)]
    return [(app(E, x), app(E, y), _lab('D-deep', '%s;%s' % (hn, pn), [lem, J1, NF], 'kernel+comp'))
            for hn, E, lem in heads for pn, x, y in pairs]


def _rows_q19i():
    heads = [('F00·S', app(F(0, 0), S), 'noHnf_F_apps'), ('F01·S', app(F(0, 1), S), 'noHnf_F_apps'),
             ('F00·SS', app(F(0, 0), SS), 'noHnf_F_apps'), ('cSF00', cSF(0, 0), 'noHnf_cSF'),
             ('X1(S)', X(1, S), XN), ('cand1', C0(TW1), 'twin_ctx_noHnf')]
    inner = ([('bump%d%d;a=%d;p=%d' % (j, b, a, p), app(T(a + p, c), S, F(j, b)), app(T(a, c), S, F(j, b)),
               'bump_not_joinable') for j in range(2) for b in range(2) for a in range(2) for p in (1, 2)]
             + [('cand1', C0(TW1), C0(TW2), 'twin_ctx_not_joinable'), ('X(S)', X(1, S), X(2, S), EX)])
    return [(app(H, x), app(H, y), _lab('I-inner', '%s;%s' % (hn, inn), [lem, J1, il], 'kernel+comp'))
            for hn, H, lem in heads for inn, x, y, il in inner]


def regression_rows():
    """Q19's 1,262 argument-difference rows, in Q19's order (q19, q19n, q19d, q19i)"""
    for n, x, y in NFPAIRS:
        assert P.is_nf(x) and P.is_nf(y) and x != y, n
    return _rows_q19() + _rows_q19n() + _rows_q19d() + _rows_q19i()


# --- set files --------------------------------------------------------------------------------------------------------
HEADERS = {
    'engine': '# Stage 452 engine-state set (Theorem S\'): python3 stage452_sets.py write engine OUT\n',
    'regress': '# Stage 452 regression set (Q19 argument-difference rows): python3 stage452_sets.py write regress OUT\n',
    'engine-ext': '# Stage 452 engine-state set, n = 5..10 (Theorem S\'): python3 stage452_sets.py write engine-ext OUT\n',
}
EXT_NS = range(5, 11)                                # engine-ext: the first state's n; with p <= 3 every state has b <= 4


def rows_for(kind):
    if kind == 'engine':
        return engine_rows()
    if kind == 'engine-ext':
        return engine_rows(ns=EXT_NS)
    return regression_rows()


def render(rows, kind):
    """the stage447_sep set-file text (`t | u | label` per line, one '#' header line)"""
    lines = [HEADERS[kind]]
    for t, u, lab in rows:
        if '|' in lab or '\n' in lab:
            raise ValueError('bad label %r' % lab)
        lines.append('%s | %s | %s\n' % (show(t), show(u), lab))
    return ''.join(lines)


def main(argv):
    if len(argv) == 3 and argv[0] == 'write' and argv[1] in HEADERS:
        rows = rows_for(argv[1])
        with open(argv[2], 'w') as f:
            f.write(render(rows, argv[1]))
        print(len(rows), 'rows ->', argv[2])
    else:
        raise SystemExit('usage: write engine|engine-ext|regress OUT')


if __name__ == '__main__':
    main(sys.argv[1:])
