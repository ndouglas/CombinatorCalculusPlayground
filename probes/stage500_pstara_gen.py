# Stage 500: Python twin of the stratum P*A of Universality/SpineHole.lean (`SpineHole.pA`, `eaF`, `inPStarA`) and the
# generator of the s500 block of Universality/SpineHoleInst.lean.
#
# R51 (docs/rta97-r51-recon-2026-12-12.md §2-3) defines P*A: P* (Spine lemma, generalized Transfer, Lemma N, Lemma L)
# plus Lemma A (EA(t, x) for spine-holed t). The kernel predicate is a Boolean function on one-Y terms over {S, Y}
# (Y = the hole); this file is a line-by-line twin of it:
#
#   pA s t = (countY t = 1 and live H(t))                      Lemma L
#         or (t = a X, a constant-free, X spine-holed)          Spine
#         or (t = a X, a constant-free, H(a) != 10 or BEKW(a) = 34, pA X)       generalized Transfer
#         or (t = X x, x constant-free, pA X, BEKW_Y(X) = 34)                    Lemma N (function side)
#         or (t = X x, x constant-free, X spine-holed, EA(X, x))                  Lemma A
#   EA = eaF s (tsz t) t x; eaF 0 = false; eaF (n+1) t x = live-at-t-x or eaStep (eaF n)
#
# BEKW_Y reads Y as state s (24 for P1/P2, 23 for P3, 25 for P4). Tables: H from probes/stage492_certaut_gen.py
# (= CertAut.lean), BEKW from probes/stage468_hnfaut.py (= HnfAut.lean).
#
# The block (between `-- BEGIN s500` / `-- END s500`) holds the expected kernel values: which of the 97 deep-equal
# rows (SpineBottomData.deq97, by class) lie in P*A, how many rows of Stage 496's census and of Certify's p*_nf lists
# do, and the per-size P*A counts on the full one-hole slice <= SLICE leaves for the three BEKW classes (the kernel
# re-derives them by `decide +kernel` over its own enumeration `SpineHole.ctxsN`).
#
# Deterministic; single process; < 300 MB, < 10 s for the block (the <= 11-leaf comparison in the tests is slower).
#
# Usage (from probes/): python3 -B stage500_pstara_gen.py [--write | --emit | --check | --counts N]
import functools
import os
import re
import sys

import stage492_certaut_gen as G92
import stage468_hnfaut as G68

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality')
OUT = os.path.join(LEAN_DIR, 'SpineHoleInst.lean')

_HT = G92.h_table()
_S1 = [k for k in range(G92.NH) if G92.H_SORTS[k] == 1]
ACC, DEAD = 4, 11
LIVE = frozenset(q for q in _S1 if q not in (ACC, DEAD))
SIGMA = {1: 24, 2: 24, 3: 23, 4: 25}     # BEKW state of each class's twins (kernel: SpineHoleInst `st_P*`)
SLICE = 8                                # kernel slice: all one-hole contexts with <= SLICE leaves
CACHE = 1 << 20                          # bound of every memo table

# terms: 'S' | 'Y' | ('@', f, x)


def hd(a, b):
    return _HT.get((a, b), 63)


def bd(a, b):
    """HnfAut.d (rows/columns < 35; the kernel's out-of-range default is 34)"""
    if a < 35 and b < 35:
        return G68.d(a, b) % 35
    return 34


def live(q):
    return q in LIVE


@functools.lru_cache(maxsize=CACHE)
def H(t):
    """C45.h: S = 0, Y = 1"""
    if t == 'S':
        return 0
    if t == 'Y':
        return 1
    return hd(H(t[1]), H(t[2]))


@functools.lru_cache(maxsize=CACHE)
def stG(s, t):
    """SpineHole.stG: BEKW with Y read as state s"""
    if t == 'S':
        return 0
    if t == 'Y':
        return s
    return bd(stG(s, t[1]), stG(s, t[2]))


def st(t):
    """BEKW of a constant-free term (`st (toTerm t)`)"""
    return stG(34, t)   # the Y value is irrelevant on constant-free terms


@functools.lru_cache(maxsize=CACHE)
def countY(t):
    if t == 'S':
        return 0
    if t == 'Y':
        return 1
    return countY(t[1]) + countY(t[2])


def noC(t):
    return countY(t) == 0


@functools.lru_cache(maxsize=CACHE)
def spineY(t):
    if t == 'Y':
        return True
    if t == 'S':
        return False
    return noC(t[1]) and spineY(t[2])


def tsz(t):
    return 1 if t in ('S', 'Y') else tsz(t[1]) + tsz(t[2]) + 1


def headOk(f):
    """SpineBottom.headOk on a constant-free term"""
    if f == 'S':
        return True
    if f[1] == 'S':
        return True
    return st(f) == 34


@functools.lru_cache(maxsize=CACHE)
def anchored(t):
    """SpineBottom.anchored on a constant-free term"""
    if t == 'S':
        return True
    return headOk(t[1]) and anchored(t[2])


def is_S(t):
    return t == 'S'


SS = ('@', 'S', 'S')
SSS = ('@', 'S', SS)


def app(f, x):
    return ('@', f, x)


def ea_head(s, rec, a, R, x):
    """SpineHole.eaHead (first-match on `a`, as Lean compiles the match)"""
    if a == SS or a == SSS:
        return rec(R, x)
    if a != 'S' and a[0] == '@' and a[1] == 'S':
        u = a[2]
        return rec(R, x) and (H(app(u, x)) != 10 or st(app(u, x)) == 34)
    if a != 'S' and a[1] == SS:
        u = a[2]
        if anchored(x) and (is_S(u) or st(u) == 34):
            return True
        return stG(s, app(R, x)) == 34 and (rec(R, x) or rec(app(u, R), x))
    return False


def ea_step(s, rec, t, x):
    """SpineHole.eaStep"""
    if t in ('S', 'Y'):
        return False
    a, R = t[1], t[2]
    if a == 'S':
        return True
    if st(a) == 34:
        return True
    if ea_head(s, rec, a, R, x):
        return True
    return H(a) in (6, 7) and stG(s, app(R, x)) == 34 and rec(R, x)


@functools.lru_cache(maxsize=CACHE)
def eaF(s, n, t, x):
    if n == 0:
        return False
    tx = app(t, x)
    if countY(tx) == 1 and live(H(tx)):
        return True
    return ea_step(s, lambda R, y: eaF(s, n - 1, R, y), t, x)


def ea(s, t, x):
    return eaF(s, tsz(t), t, x)


@functools.lru_cache(maxsize=CACHE)
def pA(s, t):
    """SpineHole.pA"""
    if t == 'S':
        return False
    if t == 'Y':
        return True
    f, x = t[1], t[2]
    if countY(t) == 1 and live(H(t)):
        return True
    if noC(f) and spineY(x):
        return True
    if noC(f) and (H(f) != 10 or st(f) == 34) and pA(s, x):
        return True
    if noC(x) and pA(s, f) and stG(s, f) == 34:
        return True
    return noC(x) and spineY(f) and ea(s, f, x)


def clear_caches():
    for fn in (H, stG, countY, spineY, anchored, eaF, pA):
        if hasattr(fn, 'cache_clear'):    # tests may swap in un-cached mutants
            fn.cache_clear()


# --- enumeration (the order of SpineHoleInst.lean's `ctxsN` / `puresN`) -------------------------------------------

@functools.lru_cache(maxsize=None)
def pures(n):
    if n == 1:
        return ('S',)
    return tuple(app(f, x) for k in range(1, n) for f in pures(k) for x in pures(n - k))


def contexts(n):
    """all one-hole contexts with n leaves: for each split k, pure f with hole x, then hole f with pure x"""
    if n == 1:
        yield 'Y'
        return
    for k in range(1, n):
        for f in pures(k):
            for x in contexts(n - k):
                yield app(f, x)
        for f in contexts(k):
            for x in pures(n - k):
                yield app(f, x)


def slice_counts(nmax, s):
    """[(n, #contexts with n leaves, #in P*A)] for n = 1..nmax"""
    out = []
    for n in range(1, nmax + 1):
        tot = inp = 0
        for t in contexts(n):
            tot += 1
            inp += pA(s, t)
        out.append((n, tot, inp))
    return out


# --- the repo's context lists ---------------------------------------------------------------------------------------

def parse_lean_ctx(src):
    toks = re.findall(r'\(|\)|\.app|\.S|\.hole', src)
    pos = 0

    def go():
        nonlocal pos
        tk = toks[pos]
        pos += 1
        if tk == '.S':
            return 'S'
        if tk == '.hole':
            return 'Y'
        assert tk == '(' and toks[pos] == '.app'
        pos += 1
        f, x = go(), go()
        assert toks[pos] == ')'
        pos += 1
        return ('@', f, x)
    r = go()
    assert pos == len(toks)
    return r


def lean_rows(fname, name, nfields):
    """[(fields..., ctx)] of a Lean list `def name : List ...` (fields = the leading Nat components)"""
    src = open(os.path.join(LEAN_DIR, fname)).read()
    body = src.split('def %s : List ' % name)[1].split(':= [', 1)[1].split(']\n')[0]
    out = []
    for line in filter(str.strip, body.split('\n')):
        line = line.strip().rstrip(',')
        if nfields == 0:
            out.append((parse_lean_ctx(line),))
        else:
            m = re.match(r'\(' + r'(\d+), ' * nfields + r'(.*)\)$', line)
            out.append(tuple(int(m.group(i + 1)) for i in range(nfields)) + (parse_lean_ctx(m.group(nfields + 1)),))
    return out


def build():
    deq = lean_rows('SpineBottomData.lean', 'deq97', 2)
    assert len(deq) == 97
    deq_in = [i for i, (k, _, c) in enumerate(deq) if pA(SIGMA[k], c)]
    census = lean_rows('SpineBottomData.lean', 'census', 2)
    assert len(census) == 200
    census_in = sum(1 for (k, _, c) in census if pA(SIGMA[k], c))
    nf = []
    for k in (1, 2, 3, 4):
        nf += [(k, c) for (_, c) in lean_rows('Certify.lean', 'p%d_nf' % k, 1)]
    assert len(nf) == 55
    nf_in = sum(1 for (k, c) in nf if pA(SIGMA[k], c))
    sl = {s: [c for (_, _, c) in slice_counts(SLICE, s)] for s in (24, 23, 25)}
    tot = [t for (_, t, _) in slice_counts(SLICE, 24)]
    return {'deq_in': deq_in, 'deq_cls': [deq[i][0] for i in deq_in], 'census_in': census_in, 'nf_in': nf_in,
            'slice': sl, 'slice_tot': tot}


# --- emission -------------------------------------------------------------------------------------------------------
BEGIN = '-- BEGIN s500 (generated by probes/stage500_pstara_gen.py --write; do not edit by hand)'
END = '-- END s500'


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def emit(res):
    out = [BEGIN]
    out.append('/-- the rows of `SpineBottom.deq97` (index in `deq_f47 ++ deq_fr50`) whose context is in P*A for its class. -/')
    out.append('def deqPA : List Nat := %s' % lean_list(res['deq_in']))
    out.append('')
    out.append('/-- their classes (P1 30, P2 7, P4 7). -/')
    out.append('def deqPAcls : List Nat := %s' % lean_list(res['deq_cls']))
    out.append('')
    out.append('/-- rows of Stage 496\'s census (200) in P*A for their class. -/')
    out.append('abbrev censusPA : Nat := %d' % res['census_in'])
    out.append('')
    out.append('/-- rows of Certify\'s `p1_nf … p4_nf` (55) in P*A for their class. -/')
    out.append('abbrev nfPA : Nat := %d' % res['nf_in'])
    out.append('')
    out.append('/-- the number of one-hole contexts with `n` leaves, `n = 1 … %d`. -/' % SLICE)
    out.append('def sliceTot : List Nat := %s' % lean_list(res['slice_tot']))
    out.append('')
    for s, name in ((24, 'slice24'), (23, 'slice23'), (25, 'slice25')):
        out.append('/-- P*A counts at BEKW class %d, `n = 1 … %d` leaves. -/' % (s, SLICE))
        out.append('def %s : List Nat := %s' % (name, lean_list(res['slice'][s])))
        out.append('')
    out.append(END)
    return '\n'.join(out)


def block_on_disk(path=OUT):
    text = open(path).read()
    i, j = text.index(BEGIN), text.index(END)
    return text[i:j + len(END)]


def splice(text, block):
    i, j = text.index(BEGIN), text.index(END)
    return text[:i] + block + text[j + len(END):]


def main(argv):
    if '--counts' in argv:
        n = int(argv[argv.index('--counts') + 1])
        for s in (24, 23, 25):
            print(s, slice_counts(n, s))
        return 0
    res = build()
    if '--emit' in argv:
        print(emit(res))
        return 0
    if '--write' in argv:
        text = open(OUT).read()
        open(OUT, 'w').write(splice(text, emit(res)))
        return 0
    if '--check' in argv:
        ok = block_on_disk() == emit(res)
        print('block matches' if ok else 'BLOCK DIFFERS')
        return 0 if ok else 1
    print(res)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
