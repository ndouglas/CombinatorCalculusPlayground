# Stage 498: the Lean data generator for Universality/C43PData.lean (R50's Lemma L, Stage 497, in the kernel).
#
# R50 (docs/rta97-r50-recon-2026-12-12.md §3) proved Lemma L (every one-Y term whose H state is live S-reduces, Y
# inert, to a term with the Y at the end of a chain of hnf arguments) by a Profile lemma reduced to 378 symbolic
# obligations, each discharged by a proof tree of a symbolic prover (probes/prototypes/stage497/symexp.py, untracked).
# This generator re-derives everything from the H table of probes/stage492_certaut_gen.py (= CertAut.lean's table) and
# re-runs the prover in the exact rule format of the Lean checker (C43PCheck.lean `runChk`):
#
# * symbolic terms (shared with stage494_c45_gen.py): 'S' | ('X', r, 0) | ('T', q, s) | ('@', f, x);
# * tokens (Lean `ETok`, encoded as Nat): 0 lemE, 1 step, 2 hnfU, 3 hnfC, 4 unfold, 5 + i split i;
#   - lemE: head T q s applied to T-free arguments whose states keep H live from q (the induction hypothesis E(t'));
#   - step: head S with >= 3 arguments, one S-step;
#   - hnfU / hnfC: `S A B` -> A / B, `S A` -> A (hnfC); the hnf arguments are persistent addresses;
#   - unfold: head X r, r in {6, 7, 8, 9}, the cases Q_r (C45Sem q67/q8/q9);
#   - split i: >= 2 copies of T, keep copy i, the others become pure placeholders of their omega-state (Z-split).
# * obligations (q, s, r, w): (q, s) one of the 34 reachable pairs with q live, r a pure state with d(r, q) live, w = []
#   or [x] with d(d(r, q), x) live (R48 (T2): live words have length <= 1). 378 in all.
#
# Every emitted proof is re-checked by `check` (a line-by-line Python twin of the Lean `runChk`) before emission.
# Emitted between `-- BEGIN c43pdata` / `-- END c43pdata`. Deterministic; single process; < 50 MB, < 5 s.
#
# Usage (from probes/): python3 -B stage498_c43p_gen.py [--write | --emit | --check | --stats]
import os
import sys

import stage494_c45_gen as G94

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality', 'C43PData.lean')

hd = G94.hd
S0 = G94.S0
S1 = G94.S1
PAIRS = G94.PAIRS
ACC, DEAD = 4, 11
LIVE = tuple(q for q in S1 if q not in (ACC, DEAD))
CHUNK = 40          # obligations per decide

lit, app, nT, st, spine, track = G94.lit, G94.app, G94.nT, G94.st, G94.spine, G94.track


def live(q):
    return q in LIVE


def run(q, rs):
    for r in rs:
        q = hd(q, r)
    return q


def obligations():
    """(q, s, r, w) in the order of the Lean list."""
    out = []
    for (q, s) in PAIRS:
        if not live(q):
            continue
        for r in S0:
            p = hd(r, q)
            if not live(p):
                continue
            out.append((q, s, r, ()))
            for x in S0:
                if live(hd(p, x)):
                    out.append((q, s, r, (x,)))
    return out


def root(q, s, r, w):
    return app(lit(r, 0), ('T', q, s), *[lit(x, 0) for x in w])


# --- the Python twin of the Lean checker -----------------------------------------------------------------------------
LEME, STEP, HNFU, HNFC, UNFOLD = 0, 1, 2, 3, 4


def split_tok(i):
    return 5 + i


def apply(tok, e):
    """premises (list) or None: exactly Lean's `eapply`"""
    if tok >= 5:
        i = tok - 5
        n = nT(e)
        return [track(e, i)] if 2 <= n and i < n else None
    h, args = spine(e)
    if tok == LEME:
        if h != 'S' and h[0] == 'T' and all(nT(a) == 0 for a in args) and live(run(h[1], [st(a) for a in args])):
            return []
        return None
    if tok == STEP:
        if h == 'S' and len(args) >= 3:
            a, b, d = args[:3]
            return [app(('@', ('@', a, d), ('@', b, d)), *args[3:])]
        return None
    if tok == HNFU:
        return [args[0]] if h == 'S' and len(args) == 2 else None
    if tok == HNFC:
        return [args[-1]] if h == 'S' and len(args) in (1, 2) else None
    if tok == UNFOLD:
        if h != 'S' and h[0] == 'X' and h[1] in (6, 7, 8, 9):
            return [app(c, *args) for c in G94.ucases(h[1], 0)]
        return None
    return None


def check(toks, goals):
    gs = list(goals)
    for t in toks:
        if not gs:
            return False
        cs = apply(t, gs[0])
        if cs is None:
            return False
        gs = cs + gs[1:]
    return not gs


# --- the prover (R50's symexp.prove, in the checker's rule format) ----------------------------------------------------
class Fail(Exception):
    pass


def hstate(e):
    """H state with every T q s read as q (the copies' own state)"""
    if e == 'S':
        return 0
    if e[0] == 'X':
        return e[1]
    if e[0] == 'T':
        return e[1]
    return hd(hstate(e[1]), hstate(e[2]))


def hst_keep(e, k):
    """H state with copy k of T kept (state q) and the others at their omega-state s"""
    return hstate(track(e, k))


def prove(e, depth=0):
    """a proof tree (tok, [subtrees]); mirrors symexp.prove (first non-accepted copy in a split)"""
    if depth > 60:
        raise Fail('depth')
    n = nT(e)
    if n == 0:
        raise Fail('no T')
    if n >= 2:
        errs = []
        for k in range(n):
            if hst_keep(e, k) == ACC:
                continue
            try:
                return (split_tok(k), [prove(track(e, k), depth + 1)])
            except Fail as ex:
                errs.append(str(ex))
        raise Fail('split: ' + ' | '.join(errs))
    h, args = spine(e)
    if h != 'S' and h[0] == 'T':
        if apply(LEME, e) is not None:
            return (LEME, [])
        raise Fail('lemma inapplicable')
    if h == 'S':
        if len(args) == 1:
            return (HNFC, [prove(args[0], depth + 1)])
        if len(args) == 2:
            if nT(args[0]):
                return (HNFU, [prove(args[0], depth + 1)])
            return (HNFC, [prove(args[1], depth + 1)])
        return (STEP, [prove(apply(STEP, e)[0], depth + 1)])
    if h[0] == 'X' and h[1] in (6, 7, 8, 9):
        return (UNFOLD, [prove(c, depth + 1) for c in apply(UNFOLD, e)])
    raise Fail('stuck head %r' % (h,))


def flatten(p, out=None):
    out = [] if out is None else out
    out.append(p[0])
    for c in p[1]:
        flatten(c, out)
    return out


def build():
    """[(q, s, r, w, toks)]; every proof re-checked"""
    res = []
    for (q, s, r, w) in obligations():
        toks = flatten(prove(root(q, s, r, w)))
        if not check(toks, [root(q, s, r, w)]):
            raise ValueError('proof rejected by the checker twin %r' % ((q, s, r, w),))
        res.append((q, s, r, w, toks))
    return res


def t2_facts():
    """the finite facts behind the coverage lemma, as Python asserts (Lean re-checks them by decide)"""
    for q in (ACC, DEAD):
        assert all(hd(q, r) == q for r in S0)
    for (q, s) in PAIRS:
        for r in S0:
            p = hd(r, q)
            assert live(p) or p in (ACC, DEAD)
            for x in S0:
                p1 = hd(p, x)
                assert live(p1) or p1 in (ACC, DEAD)
                if live(p1):
                    assert all(hd(p1, y) in (ACC, DEAD) for y in S0)
            if not live(q):
                assert p in (ACC, DEAD)
    assert all(hd(1, r) in (ACC, DEAD) for r in S0)
    return True


# --- the stratum P (Python twin of C43P.lean `inPT` on one-hole contexts) -----------------------------------------------
def _bekw():
    import stage468_hnfaut as G68
    return G68.d


def ctx_state(t):
    """(H state, BEKW state or None, has hole) of a context: 'S' | 'Y' | ('@', f, x)"""
    if t == 'S':
        return 0, 0, False
    if t == 'Y':
        return 1, None, True
    a, ba, ya = ctx_state(t[1])
    b, bb, yb = ctx_state(t[2])
    bd = _bekw()(ba, bb) if not (ya or yb) else None
    return hd(a, b), bd, ya or yb


def in_p(t):
    """C43P.inPT on a context with one hole (Y)"""
    q, _, _ = ctx_state(t)
    if live(q):
        return True
    if t == 'S' or t == 'Y':
        return False
    f, x = t[1], t[2]
    hf, bf, yf = ctx_state(f)
    if yf:
        return False
    return (hf != 10 or bf == 34) and in_p(x)


def strata_counts(nmax):
    """{n: (H-rejected one-hole contexts with n leaves, of which in P)} by a counting DP over (H, BEKW) / (H, inP)"""
    from collections import Counter
    bd = _bekw()
    pure = {1: Counter({(0, 0): 1})}
    hole = {1: Counter({(1, live(1)): 1})}
    out = {}
    for n in range(2, nmax + 1):
        pc, hc = Counter(), Counter()
        for k in range(1, n):
            for (a, ba), ca in pure[k].items():
                for (b, bb), cb in pure[n - k].items():
                    pc[(hd(a, b), bd(ba, bb))] += ca * cb
                for (b, pb), cb in hole[n - k].items():
                    q = hd(a, b)
                    hc[(q, live(q) or ((a != 10 or ba == 34) and pb))] += ca * cb
            for (a, pa_), ca in hole[k].items():
                for (b, bb), cb in pure[n - k].items():
                    q = hd(a, b)
                    hc[(q, live(q))] += ca * cb
        pure[n], hole[n] = pc, hc
    for n in range(1, nmax + 1):
        rej = sum(c for (q, _), c in hole[n].items() if q != ACC)
        inp = sum(c for (q, p), c in hole[n].items() if q != ACC and p)
        acc_p = sum(c for (q, p), c in hole[n].items() if q == ACC and p)
        out[n] = (rej, inp, acc_p)
    return out


# --- emission -------------------------------------------------------------------------------------------------------
BEGIN = '-- BEGIN c43pdata (generated by probes/stage498_c43p_gen.py --write; do not edit by hand)'
END = '-- END c43pdata'


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def emit(res):
    out = [BEGIN]
    out.append('-- %d obligations `(q, s, r, w, proof tokens)`; tokens: 0 lemE, 1 step, 2 hnfU, 3 hnfC, 4 unfold, '
               '5+i split i' % len(res))
    out.append('')
    chunks = [res[i:i + CHUNK] for i in range(0, len(res), CHUNK)]
    for j, ch in enumerate(chunks):
        out.append('def eobl_%d : List (Nat × Nat × Nat × List Nat × List Nat) := [' % j)
        out.append(',\n'.join('  (%d, %d, %d, %s, %s)' % (q, s, r, lean_list(w), lean_list(t))
                              for q, s, r, w, t in ch) + ']')
        out.append('')
    out.append('def eobl : List (Nat × Nat × Nat × List Nat × List Nat) := %s'
               % ' ++ '.join('eobl_%d' % j for j in range(len(chunks))))
    out.append('')
    for j in range(len(chunks)):
        out.append('theorem eobl_chk_%d : checkE eobl_%d = true := by decide +kernel' % (j, j))
    out.append('')
    out.append('theorem eobl_chk : checkE eobl = true := by')
    out.append('  simp only [eobl, checkE_append, %s, Bool.and_self]'
               % ', '.join('eobl_chk_%d' % j for j in range(len(chunks))))
    out.append('')
    out.append('theorem eobl_covers : coversE eobl = true := by decide +kernel')
    out.append(END)
    return '\n'.join(out)


def block_on_disk(path=OUT):
    text = open(path).read()
    i, j = text.index(BEGIN), text.index(END)
    return text[i:j + len(END)]


def splice(text, block):
    i, j = text.index(BEGIN), text.index(END)
    return text[:i] + block + text[j + len(END):]


def stats(res):
    lens = [len(t) for _, _, _, _, t in res]
    print('obligations', len(res), 'tokens min/max/sum', min(lens), max(lens), sum(lens))


def main(argv):
    t2_facts()
    res = build()
    if '--stats' in argv:
        stats(res)
        return 0
    blk = emit(res)
    if '--emit' in argv:
        print(blk)
        return 0
    if '--write' in argv:
        text = open(OUT).read()
        with open(OUT, 'w') as f:
            f.write(splice(text, blk))
        return 0
    if '--check' in argv:
        ok = block_on_disk() == blk
        print('block on disk matches' if ok else 'block on disk DIFFERS')
        return 0 if ok else 1
    stats(res)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
