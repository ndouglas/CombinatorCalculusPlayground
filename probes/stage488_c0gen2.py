# Stage 488: the Lean data generator for Universality/C0Family2.lean (three word-set families O, D, W) and
# Universality/NPLift.lean (the NP prefix family and the 50-pair census list).
#
# Word-set pair family expressions (mirror C0Family2.WExp): ('leaf', t, u) | ('app', f, x) | ('alt', e, (e1, ...)) |
# ('star', words, e), a word being a tuple of steps ('L', g) / ('R', g) listed INNERMOST FIRST here (Lean's `Word`
# lists the same steps outermost first, see `lean_word`). P1 twins z1 / z2 (Twins.lean). With
#   OW = {S □, S S □, S □ S},  TW = {□ S, □ (S S)},  core = S^n (S^k z) (S^j S)  (n >= 3, k >= 2, j >= 2):
#   O = OW* ( TW* core )
#   D = OW* ( (S S □)* (S^n (S^k z)) (S^j S) )
#   W = OW* ( S S S (X[z]) (S^j S) ),  X in {S □, S S □}* S □  |  (S □)* S S □  |  □  |  (S □)* S ((S □)* S □) S
# Each family gets one automaton: the Stage 472 / 473 family GF0.0 completion (stage473_famgen.fam_gf, generic watch of
# the twin pair) seeded with every member whose stars are unrolled 0 .. 3 words (`unroll`), origin names quotiented by
# `canon_layers`: a run of more than two layer words of OW, TW or {S □, S S □} at the top of a term is named by its top
# two words over the rest, then Stage 487's tower / spine collapse. Uniformity is the exact run-set abstraction checked
# in Lean (C0Family2.wok / wmem_coll): each star carries the least collection of run-set pairs containing its base and
# closed under every word of its set (computed here; Lean only checks containment and closure up to set equality).
#
# NP (NPLift.lean): after a fixed number of head steps that never look inside the wrapper w = S^k z, five census pairs
# become apps (P w) items with P in {w T (S T (w T)), w T (S w T), w T S (w T (T (w T)) S)} (T = S (S S)). The
# prefix family (a C0Family.PExp; every w an independent tower star S^k z, k >= 1) gets a GF0.0 completion whose top
# collection has, for every pair, a state pair outside reach with BOTH states outside Pre (the states of S, S a, S a b).
#
# Emitted between BEGIN / END lines (the rest of each Lean file is hand-written):
#   C0Family2.lean: `TreeAut.aut<X>` (reach := []), `C0Family2.aut<X>_rr`, `fam<X>_C<i>` (stars in post-order),
#                   `census<X> : List (Term × Term)` (R43 census frontier pairs in X and in none of G / P / T / H);
#   NPLift.lean:    `TreeAut.autNP`, `NPLift.autNP_rr`, `NPLift.npW_C` (the tower star collection), and
#                   `NPLift.census50 : List (Term × Term)` (all 50 R43 census frontier pairs, file order).
# Deterministic; single process; small (< 1 GB, about a minute).
#
# Usage (from probes/): python3 -B stage488_c0gen2.py [--write | --emit | --check]
import ast
import itertools
import os
import re
import sys
from typing import NamedTuple

import stage447_sep as P
import stage450_gf as GF
import stage473_famgen as F
import stage487_c0gen as C

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')
OUT2 = os.path.join(LEAN, 'C0Family2.lean')
OUTNP = os.path.join(LEAN, 'NPLift.lean')

S = P.S
Z1, Z2 = C.Z1, C.Z2
SS = (S, S)
LS, LSS, RS, RSS = ('L', S), ('L', SS), ('R', S), ('R', SS)
OW = ((LS,), (LSS,), (LS, RS))
TW = ((RS,), (RSS,))
SW = ((LS,), (LSS,))
SEED_U = 3
LAYER_M = 2
NP_LO = 1                      # NP towers S^k z with k >= NP_LO
T2 = C.tower(2, S)             # T = S (S S)

CENSUS50 = (
    'S S S (S (S (S (S (S (S (S (S S) S) (S S S))))))) (S (S S))',
    'S (S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S',
    'S S (S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S',
    'S (S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S))))',
    'S S S (S (S (S (S S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S S S (S (S (S (S (S S) S) (S S S)))) (S (S (S S)) S S)',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S S S))',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S))) S',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S S)))',
    'S S (S (S S)) (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S (S S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)))',
    'S S (S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S S S (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S (S S)))',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S S',
    'S (S S (S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)))',
    'S (S S) S (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S',
    'S S (S S) (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S (S S S (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S)))',
    'S (S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S)',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) (S S)',
    'S S S (S (S (S (S (S (S (S S) S) (S S S)) S)))) (S (S S))',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S (S (S S))))',
    'S S S (S (S S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S (S S (S S)) (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S S S S (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S (S S S (S (S (S (S (S (S S) S) (S S S)))))) S (S (S S))',
    'S S S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S S S (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S)) S',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S S (S (S S)))',
    'S S S (S (S (S (S (S S) S) (S S S)))) (S (S S) S (S S))',
    'S S (S S S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S (S S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S)))',
    'S (S (S (S S S (S (S (S (S (S (S S) S) (S S S)))))))) S S',
    'S S S (S (S (S (S (S S) S) (S S S)))) (S S S (S (S S)))',
    'S (S S S) (S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S S (S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S)))',
    'S S S (S S (S (S (S (S (S (S S) S) (S S S)))))) (S (S S))',
    'S (S (S S S (S (S (S (S (S (S S) S) (S S S))))))) S (S S)',
    'S S (S S) S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S (S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S (S S)))',
    'S (S (S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))))',
    'S (S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))) S',
    'S (S (S S)) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)) S',
    'S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S (S S)))',
    'S (S (S (S S))) (S (S (S (S (S (S S) S) (S S S))))) (S (S S))',
    'S S (S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S)))',
    'S (S (S S S) (S (S (S (S (S (S S) S) (S S S))))) (S (S S)))',
    'S S S (S (S (S S (S (S (S (S S) S) (S S S)))))) (S (S S))',
)


# --- word-set pair family expressions ------------------------------------------------------------------------------
def leaf(t, u=None):
    return ('leaf', t, t if u is None else u)


def app(f, x):
    return ('app', f, x)


def alt(e, es):
    return ('alt', e, tuple(es))


def star(words, e):
    return ('star', tuple(tuple(w) for w in words), e)


def ap_word(w, x):
    for d, g in w:
        x = (g, x) if d == 'L' else (x, g)
    return x


def peel(t, w):
    for d, g in reversed(w):
        if t == S:
            return None
        if d == 'L':
            if t[0] != g:
                return None
            t = t[1]
        else:
            if t[1] != g:
                return None
            t = t[0]
    return t


TW_LEAF = leaf(Z1, Z2)


def chainE():
    return star([(RS,)], leaf(C.chain(3)))


def towE():
    return star([(LS,)], leaf(C.tower(2, Z1), C.tower(2, Z2)))


def argE():
    return star([(LS,)], leaf(T2))


def wrapper():
    """X[z] of family W: {S, S S}* S z | S* (S S z) | z | S* S ((S* S z) S)"""
    A = star(SW, app(leaf(S), TW_LEAF))
    B = star([(LS,)], app(leaf(SS), TW_LEAF))
    R = star([(LS,)], app(leaf(S), app(star([(LS,)], app(leaf(S), TW_LEAF)), leaf(S))))
    return alt(A, [B, TW_LEAF, R])


def fam_expr(tag):
    if tag == 'O':
        return star(OW, star(TW, app(app(chainE(), towE()), argE())))
    if tag == 'D':
        return star(OW, app(star([(LSS,)], app(chainE(), towE())), argE()))
    if tag == 'W':
        return star(OW, app(app(leaf(C.chain(3)), wrapper()), argE()))
    raise ValueError(tag)


FAMS = ('O', 'D', 'W')


def unroll(e, u):
    k = e[0]
    if k == 'leaf':
        return [(e[1], e[2])]
    if k == 'app':
        return [((a, c), (b, d)) for (a, b) in unroll(e[1], u) for (c, d) in unroll(e[2], u)]
    if k == 'alt':
        return unroll(e[1], u) + [p for x in e[2] for p in unroll(x, u)]
    out = []
    base = unroll(e[2], u)
    for n in range(u + 1):
        for seq in itertools.product(e[1], repeat=n):
            for (a, b) in base:
                for w in seq:
                    a, b = ap_word(w, a), ap_word(w, b)
                out.append((a, b))
    return out


def is_mem(e, t, u):
    k = e[0]
    if k == 'leaf':
        return t == e[1] and u == e[2]
    if k == 'app':
        return t != S and u != S and is_mem(e[1], t[0], u[0]) and is_mem(e[2], t[1], u[1])
    if k == 'alt':
        return is_mem(e[1], t, u) or any(is_mem(x, t, u) for x in e[2])
    if is_mem(e[2], t, u):
        return True
    for w in e[1]:
        a, b = peel(t, w), peel(u, w)
        if a is not None and b is not None and is_mem(e, a, b):
            return True
    return False


def canon_layers(wordsets, mt=LAYER_M, ms=C.SPINE_M):
    base = C.canon_mk(mt, ms)
    wsets = [sorted(ws, key=lambda w: -len(w)) for ws in wordsets]
    memo = {}

    def canon(t):
        if t == S:
            return t
        r = memo.get(t)
        if r is None:
            r = memo[t] = top((canon(t[0]), canon(t[1])))
        return r

    def top(t):
        for ws in wsets:
            seq, z = [], t
            while True:
                for w in ws:
                    x = peel(z, w)
                    if x is not None and x != S:
                        seq.append(w)
                        z = x
                        break
                else:
                    break
            if len(seq) > mt:
                for w in reversed(seq[:mt]):
                    z = ap_word(w, z)
                return z
        return base(t)
    return canon


def collections(rows, sv, e):
    """(top collection, star collections in post-order); stars close under every word of their set"""
    runs = C.runs_fn(rows, sv)
    app_set = C.app_set
    stars = []

    def word_ap(w, p):
        a, b = p
        for d, g in w:
            G = runs(g)
            a, b = ((app_set(rows, G, a), app_set(rows, G, b)) if d == 'L'
                    else (app_set(rows, a, G), app_set(rows, b, G)))
        return (a, b)

    def go(e):
        k = e[0]
        if k == 'leaf':
            return {(runs(e[1]), runs(e[2]))}
        if k == 'app':
            Fc, Xc = go(e[1]), go(e[2])
            return {(app_set(rows, a, c), app_set(rows, b, d)) for (a, b) in Fc for (c, d) in Xc}
        if k == 'alt':
            out = set(go(e[1]))
            for x in e[2]:
                out |= go(x)
            return out
        L = set(go(e[2]))
        todo = sorted(L, key=C._pkey)
        while todo:
            p = todo.pop()
            for w in e[1]:
                nx = word_ap(w, p)
                if nx not in L:
                    L.add(nx)
                    todo.append(nx)
        stars.append(L)
        return L
    top = go(e)
    return top, stars


class Data(NamedTuple):
    tag: str
    n: int
    sv: int
    trip: list
    rows: list
    reach: list
    colls: list
    top: list


def complete(tag, e, seeds, h=0):
    W = GF._generic_watch(Z1, Z2)
    cert = F.fam_gf(seeds, h, 0, W, canon_layers([OW, TW, SW]))
    n = cert.nstates
    if cert.sv != 0:
        raise RuntimeError('stage488_c0gen2: %s: leaf state %d, expected 0' % (tag, cert.sv))
    trip = sorted(set(cert.trans))
    if len(trip) != len(cert.trans):
        raise RuntimeError('stage488_c0gen2: %s: duplicate transitions' % tag)
    rows = [sorted((b, r) for (a, b, r) in trip if a == st) for st in range(n)]
    reach = sorted(set(map(tuple, cert.reach)))
    top, stars = collections(rows, cert.sv, e)
    return Data(tag, n, cert.sv, trip, rows, reach, [C._sorted_coll(X) for X in stars], C._sorted_coll(top))


def pre_states(d):
    """Pre: the leaf state, the states of S a and of S a b"""
    p2 = {r for (b, r) in d.rows[d.sv]}
    p1 = {r for a in p2 for (b, r) in d.rows[a]}
    return {d.sv} | p2 | p1


def build(tag):
    e = fam_expr(tag)
    d = complete(tag, e, list(dict.fromkeys(unroll(e, SEED_U))))
    Rs = set(d.reach)
    bad = [p for p in d.top if not any((x, y) not in Rs for x in p[0] for y in p[1])]
    if bad:
        raise RuntimeError('stage488_c0gen2: family %s: %d top pairs not separated' % (tag, len(bad)))
    return d


# --- NP --------------------------------------------------------------------------------------------------------------
WV = 'w'                       # the opaque wrapper in symbolic head reduction


def _spine(t):
    its = []
    while isinstance(t, tuple):
        its.append(t[1])
        t = t[0]
    return t, its[::-1]


def _apps(h, its):
    for x in its:
        h = (h, x)
    return h


def subst(t, a, b):
    if t == a:
        return b
    if not isinstance(t, tuple):
        return t
    return (subst(t[0], a, b), subst(t[1], a, b))


def np_shapes():
    """the five NP shapes as terms over the opaque wrapper w (side-independent)"""
    w = WV
    SSS = C.chain(3)
    return {
        'A': ((((S, SSS), w), T2), S),                        # S (S S S) w T S
        'B': (((S, (SSS, w)), S), T2),                        # S (S S S w) S T
        'C': (((S, (S, (S, (SSS, w)))), S), S),               # S (S (S (S S S w))) S S
        'D': (((S, (S, (SSS, w))), S), SS),                   # S (S (S S S w)) S (S S)
        'E': ((((S, (S, SS)), w), T2), S),                    # S (S (S S)) w T S
    }


NP_PREFIX_ITEMS = {'A': 2, 'B': 2, 'C': 2, 'D': 2, 'E': 3}


def np_expose(t):
    """head steps (redex paths, Lean `List Bool`) until the spine head is w with >= 2 items; (paths, reduct)"""
    paths = []
    while True:
        h, its = _spine(t)
        if h == WV and len(its) >= 2:
            return paths, t
        if h != S or len(its) < 3:
            raise RuntimeError('stage488_c0gen2: NP expose stuck')
        f, g, x = its[:3]
        paths.append([True] * (len(its) - 3))
        t = _apps(((f, x), (g, x)), its[3:])


def np_split(tag):
    paths, r = np_expose(np_shapes()[tag])
    h, its = _spine(r)
    k = NP_PREFIX_ITEMS[tag]
    return paths, _apps(WV, its[:k]), its[k:]


def np_tow():
    return ('iterL', S, ('leaf', C.tower(NP_LO, Z1), C.tower(NP_LO, Z2)))


def np_pexp(t):
    """the prefix as a C0Family PExp: every w an independent tower star"""
    if t == WV:
        return np_tow()
    if t == S:
        return ('leaf', S, S)
    return ('app', np_pexp(t[0]), np_pexp(t[1]))


NP_PREFIXES = ('A', 'B', 'E')   # distinct prefix shapes (B, C, D share w T (S w T))


def np_expr():
    es = [np_pexp(np_split(tag)[1]) for tag in NP_PREFIXES]
    return ('alt', es[0], tuple(es[1:]))


def np_build():
    e = np_expr()
    seeds = list(dict.fromkeys(C.unroll(e, SEED_U)))
    W = GF._generic_watch(Z1, Z2)
    cert = F.fam_gf(seeds, 0, 0, W, canon_layers([((LS,),)]))
    n = cert.nstates
    if cert.sv != 0:
        raise RuntimeError('stage488_c0gen2: NP: leaf state %d' % cert.sv)
    trip = sorted(set(cert.trans))
    rows = [sorted((b, r) for (a, b, r) in trip if a == st) for st in range(n)]
    reach = sorted(set(map(tuple, cert.reach)))
    top, stars = C.collections(rows, cert.sv, e)
    d = Data('NP', n, cert.sv, trip, rows, reach, [C._sorted_coll(X) for X in stars], C._sorted_coll(top))
    if len(set(map(tuple, d.colls))) != 1:
        raise RuntimeError('stage488_c0gen2: NP: tower star collections differ')
    PR = pre_states(d)
    Rs = set(reach)
    bad = [p for p in d.top if not any((x, y) not in Rs and x not in PR and y not in PR for x in p[0] for y in p[1])]
    if bad:
        raise RuntimeError('stage488_c0gen2: NP: %d top pairs not NP-separated' % len(bad))
    return d


# --- census ------------------------------------------------------------------------------------------------------------
def census_pairs():
    out = []
    for s in CENSUS50:
        t = P.parse(s)
        out.append((t, C.twin_swap(t)))
    return out


def old_fams():
    return [C.fam_expr()] + [C.ext_expr(t) for t in C.EXT]


def classify():
    """for each census pair: 'G' / 'P' / 'T' / 'H' (Stage 487), 'O' / 'D' / 'W', or 'NP:<shape>'"""
    olds = list(zip(('G', 'P', 'T', 'H'), old_fams()))
    news = [(tag, fam_expr(tag)) for tag in FAMS]
    w3 = (C.tower(3, Z1), C.tower(3, Z2))
    nps = {tag: (subst(t, WV, w3[0]), subst(t, WV, w3[1])) for tag, t in np_shapes().items()}
    out = []
    for t, u in census_pairs():
        c = next((tag for tag, e in olds if C.is_mem(e, t, u)), None)
        if c is None:
            c = next((tag for tag, e in news if is_mem(e, t, u)), None)
        if c is None:
            c = next(('NP:' + tag for tag, p in nps.items() if p == (t, u)), None)
        out.append(c)
    return out


# --- emission ------------------------------------------------------------------------------------------------------------
lean_term = C.lean_term
_nats, _coll = C._nats, C._coll


def begin(tag, script='stage488_c0gen2.py'):
    return '-- BEGIN aut%s (generated by probes/%s --write; do not edit by hand)' % (tag, script)


def end(tag):
    return '-- END aut%s' % tag


DOC = {
    'O': '`OW* (□ {S, S S}*) (S^n (S^k z) (S^j S))`, OW = {`S □`, `S S □`, `S □ S`}',
    'D': '`OW* ((S S □)* (S^n (S^k z)) (S^j S))`',
    'W': '`OW* (S S S (X[z]) (S^j S))`, X in `{S □, S S □}* S □ | (S □)* S S □ | □ | (S □)* S ((S □)* S □) S`',
}


def emit_aut(d, ns, doc):
    out = ['namespace TreeAut', '']
    out.append(f'/-- {doc}:')
    out.append('family GF0.0 completion (generic watch of the twin pair), seeded with every member whose stars are')
    out.append('unrolled 0 … 3 words; runs of more than two layer words named by their top two; leaf state')
    out.append(f'`sv = 0`. {d.n} states and {len(d.trip)} transitions indexed by first state; the common-term set ({len(d.reach)}')
    out.append(f'pairs) is row-indexed in `{ns}.aut{d.tag}_rr`, so `reach` is left empty here. -/')
    out.append(f'def aut{d.tag} : Aut where')
    out.append(f'  sv := {d.sv}')
    out.append('  trans := [')
    for st, row in enumerate(d.rows):
        sep = ',' if st < d.n - 1 else ''
        body = ', '.join(f'({b}, {r})' for b, r in row)
        out.append(f'    [{body}]{sep}  -- {st}')
    out.append('  ]')
    out.append('  reach := []')
    out.append('')
    out.append('end TreeAut')
    out.append('')
    out.append(f'namespace {ns}')
    out.append('')
    out.append('open C0Family C0Family2')
    out.append('')
    out.append(f'/-- The common-term set of `aut{d.tag}`, row-indexed (the closed pair set of the completion). -/')
    out.append(f'def aut{d.tag}_rr : List (List Nat) := [')
    rr = [sorted(b for (a, b) in d.reach if a == st) for st in range(d.n)]
    for st, row in enumerate(rr):
        sep = ',' if st < d.n - 1 else ''
        out.append(f'    {_nats(row)}{sep}  -- {st}')
    out.append('  ]')
    return out


CHUNK_BUDGET = 25000          # estimated kernel work per `decide +kernel` of the reachClosedR chunks


def reach_chunks(d, ns):
    """Lean theorems proving `reachClosedR aut<X> aut<X>_rr` in kernel chunks: consecutive light rows in range
    groups; a heavy row from per-partner `pairOK` facts, each from segments of the row's transitions."""
    A, rrn = 'aut' + d.tag, 'aut%s_rr' % d.tag
    rr = [sorted(b for (a, b) in d.reach if a == st) for st in range(d.n)]
    unit = lambda a, a2: len(d.rows[a2]) * (1 + len(rr[a2]))
    cost = [sum(len(d.rows[a]) * unit(a, a2) for a2 in rr[a]) for a in range(d.n)]
    out = ['', f'-- `reachClosedR {A} {rrn}` in kernel chunks (generated; about {CHUNK_BUDGET} units of work each).',
           f'theorem {A}_rr_len : {rrn}.length = {d.n} := by decide +kernel',
           f'theorem {A}_rr0 : memN {A}.sv (rrow {rrn} {A}.sv) = true := by decide +kernel']
    groups = []                # (start, count, name)
    a = 0
    while a < d.n:
        if cost[a] > CHUNK_BUDGET:
            facts = []
            for a2 in rr[a]:
                L = max(1, CHUNK_BUDGET // max(1, unit(a, a2)))
                segs = list(range(0, len(d.rows[a]), L))
                names = []
                for i, lo in enumerate(segs):
                    nm = f'{A}_pk_{a}_{a2}_{i}'
                    names.append(nm)
                    if i < len(segs) - 1:
                        out.append(f'theorem {nm} : ((({A}.row {a}).drop {lo}).take {L}).all (pk {A} {rrn} {a2}) = true '
                                   ':= by decide +kernel')
                    else:
                        out.append(f'theorem {nm} : (({A}.row {a}).drop {lo}).all (pk {A} {rrn} {a2}) = true '
                                   ':= by decide +kernel')
                pf = names[-1]
                for i in range(len(segs) - 2, -1, -1):
                    pf = f'(all_drop_chunk {segs[i]} {L} {names[i]} {pf})'
                nm = f'{A}_ok_{a}_{a2}'
                out.append(f'theorem {nm} : pairOK {A} {rrn} {a} {a2} = true := {pf}')
                facts.append(nm)
            pf = 'rfl'
            for nm in reversed(facts):
                pf = f'(all_cons_true {nm} {pf})'
            out.append(f'theorem {A}_rrow_{a} : rrow {rrn} {a} = {_nats(rr[a])} := by decide +kernel')
            out.append(f'theorem {A}_row_{a} : pairRow {A} {rrn} {a} = true := pairRow_of_eq {A}_rrow_{a} {pf}')
            nm = f'{A}_rc_{a}'
            out.append(f'theorem {nm} : (List.range\' {a} 1).all (pairRow {A} {rrn}) = true := range\'_one_all {A}_row_{a}')
            groups.append((a, 1, nm))
            a += 1
            continue
        s0, c = a, 0
        while a < d.n and cost[a] <= CHUNK_BUDGET and c + cost[a] <= CHUNK_BUDGET:
            c += cost[a]
            a += 1
        if a == s0:
            a += 1             # a light row alone over the remaining budget (cannot happen: cost[a] <= budget)
        nm = f'{A}_rc_{s0}'
        out.append(f'theorem {nm} : (List.range\' {s0} {a - s0}).all (pairRow {A} {rrn}) = true := by decide +kernel')
        groups.append((s0, a - s0, nm))
    pf = groups[-1][2]
    for (s0, m, nm) in reversed(groups[:-1]):
        pf = f'(all_range\'_split {s0} {m} {d.n - s0 - m} {nm} {pf})'
    out.append(f'theorem {A}_reachClosedR : reachClosedR {A} {rrn} = true :=')
    out.append(f'  reachClosedR_of_parts {A}_rr0 {d.n} {A}_rr_len {pf}')
    return out


def emit_pairs(name, pairs, doc):
    out = ['', f'/-- {doc} -/', f'def {name} : List (Term × Term) := [']
    for i, (t, u) in enumerate(pairs):
        sep = ',' if i < len(pairs) - 1 else ''
        out.append(f'    ({lean_term(t)},')
        out.append(f'     {lean_term(u)}){sep}')
    out.append('  ]')
    return out


def emit_fam(d, cls):
    out = [begin(d.tag)] + emit_aut(d, 'C0Family2', 'The family-%s automaton for %s' % (d.tag, DOC[d.tag]))
    for i, X in enumerate(d.colls):
        out.append('')
        out.append(f'/-- Star {i + 1} of `fam{d.tag}` (post-order): its least word-closed collection of run-set pairs. -/')
        out.append(f'def fam{d.tag}_C{i + 1} : List (List Nat × List Nat) := {_coll(X)}')
    out += reach_chunks(d, 'C0Family2')
    mine = [p for p, c in zip(census_pairs(), cls) if c == d.tag]
    out += emit_pairs(f'census{d.tag}', mine,
                      f'R43 census frontier pairs (side 1, side 2) in family {d.tag} and in none of Stage 487\'s G / P / T / H.')
    out.append('')
    out.append('end C0Family2')
    out.append(end(d.tag))
    return '\n'.join(out)


def lean_term_w(t):
    """Lean term with the opaque wrapper printed as the variable `w`"""
    if t == WV:
        return 'w'
    if t == S:
        return 'S'
    f = lean_term_w(t[0])
    x = lean_term_w(t[1])
    return 'app %s %s' % (f if not isinstance(t[0], tuple) else '(' + f + ')',
                          x if not isinstance(t[1], tuple) else '(' + x + ')')


def _has_w(t):
    return t == WV or (isinstance(t, tuple) and (_has_w(t[0]) or _has_w(t[1])))


def lean_bools(ps):
    return '[' + ', '.join('[' + ', '.join('true' if b else 'false' for b in p) + ']' for p in ps) + ']'


def emit_np(d):
    out = [begin('NP')] + emit_aut(d, 'NPLift', 'The NP prefix-family automaton for `w T (S T (w T))`, `w T (S w T)`, '
                                   '`w T S (w T (T (w T)) S)` (w = S^k z, k ≥ %d)' % NP_LO)
    out.append('')
    out.append('/-- The collection of every tower star `S^k z` (k ≥ %d) of the prefix family (one shared list). -/' % NP_LO)
    out.append(f'def npW_C : List (List Nat × List Nat) := {_coll(d.colls[0])}')
    out += reach_chunks(d, 'NPLift')
    for tag in 'ABCDE':
        paths, pre, rest = np_split(tag)
        out.append('')
        out.append(f'/-- Shape {tag}: the head-step redex paths of `np{tag} w` and the items after its prefix. -/')
        out.append(f'def npPaths{tag} : List (List Bool) := {lean_bools(paths)}')
        out.append('')
        var = 'w' if any(_has_w(x) for x in rest) else '_'
        out.append(f'def npRest{tag} ({var} : Term) : List Term := [' + ', '.join(lean_term_w(x) for x in rest) + ']')
    out += emit_pairs('census50', census_pairs(),
                      'All 50 R43 census frontier pairs (side 1, side 2), in the order of '
                      '`probes/prototypes/stage483/fr50_all.txt`.')
    out.append('')
    out.append('end NPLift')
    out.append(end('NP'))
    return '\n'.join(out)


def block_on_disk(path, tag):
    text = open(path).read()
    i, j = text.index(begin(tag)), text.index(end(tag))
    return text[i:j + len(end(tag))]


def splice(text, tag, block):
    i, j = text.index(begin(tag)), text.index(end(tag))
    return text[:i] + block + text[j + len(end(tag)):]


def reparse(tag, block):
    sv = int(re.search(r'sv := (\d+)', block).group(1))
    tr = re.search(r'trans := (\[.*?\n  \])', block, re.S).group(1)
    T = ast.literal_eval(re.sub(r'--[^\n]*', '', tr))
    if not re.search(r'\n  reach := \[\]\n', block):
        raise RuntimeError('stage488_c0gen2: Aut.reach is expected empty')
    rr = re.search(r'def aut%s_rr : List \(List Nat\) := (\[.*?\n  \])' % tag, block, re.S).group(1)
    rr = ast.literal_eval(re.sub(r'--[^\n]*', '', rr))
    return sv, T, [(a, b) for a, row in enumerate(rr) for b in row]


def lean_word(w):
    """the Lean `Word` (outermost step first, `true` = left)"""
    return list(reversed([(d == 'L', g) for d, g in w]))


# --- checks ------------------------------------------------------------------------------------------------------------
def check_fam(d, cls):
    path = OUT2
    on_disk = block_on_disk(path, d.tag)
    same = on_disk == emit_fam(d, cls)
    sv, T, Rr = reparse(d.tag, on_disk)
    nconf, bad = F.closedS(sv, T)
    rbad = F.reachClosed(sv, T, Rr)
    e = fam_expr(d.tag)
    runs = C.runs_fn(d.rows, d.sv)
    Rs = set(d.reach)
    mem = list(dict.fromkeys(unroll(e, SEED_U + 1)))
    sep = all(any((a, b) not in Rs for a in runs(t) for b in runs(u)) for t, u in mem)
    print('[%s] block matches: %s; states %d transitions %d reach %d S-configurations %d incompatible %d '
          'reachClosed violations %d; %d members (words unrolled 0 .. %d) separated: %s; collections %s'
          % (d.tag, same, len(T), sum(len(r) for r in T), len(Rr), nconf, bad, rbad, len(mem), SEED_U + 1, sep,
             [len(X) for X in d.colls]))
    return same and bad == 0 and rbad == 0 and sep


def check_np(d):
    on_disk = block_on_disk(OUTNP, 'NP')
    same = on_disk == emit_np(d)
    sv, T, Rr = reparse('NP', on_disk)
    nconf, bad = F.closedS(sv, T)
    rbad = F.reachClosed(sv, T, Rr)
    print('[NP] block matches: %s; states %d transitions %d reach %d S-configurations %d incompatible %d '
          'reachClosed violations %d; top %d' % (same, len(T), sum(len(r) for r in T), len(Rr), nconf, bad, rbad,
                                                 len(d.top)))
    return same and bad == 0 and rbad == 0


def main(argv):
    ds = {tag: build(tag) for tag in FAMS}
    dnp = np_build()
    cls = classify()
    if None in cls:
        raise RuntimeError('stage488_c0gen2: census pairs not covered: %s' % [i for i, c in enumerate(cls) if c is None])
    if '--emit' in argv:
        for tag in FAMS:
            print(emit_fam(ds[tag], cls))
        print(emit_np(dnp))
        return 0
    if '--write' in argv:
        text = open(OUT2).read()
        for tag in FAMS:
            text = splice(text, tag, emit_fam(ds[tag], cls))
        with open(OUT2, 'w') as f:
            f.write(text)
        text = open(OUTNP).read()
        text = splice(text, 'NP', emit_np(dnp))
        with open(OUTNP, 'w') as f:
            f.write(text)
        print('wrote', os.path.normpath(OUT2), os.path.normpath(OUTNP))
    print('census classes:', {c: cls.count(c) for c in sorted(set(cls))})
    ok = all(check_fam(ds[tag], cls) for tag in FAMS)
    ok = check_np(dnp) and ok
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
