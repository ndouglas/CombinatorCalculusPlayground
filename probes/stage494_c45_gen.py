# Stage 494: the Lean data generator for Universality/C45Data.lean (R48's C45 proof, Stage 493, in the kernel).
#
# R48 proved C45 (every one-hole context H accepts is R0-certifiable) by a Profile lemma reduced to 929 finite
# symbolic obligations, each discharged by a proof tree of a symbolic certifier (probes/prototypes/stage493/symcert.py,
# untracked). This generator re-derives everything from the H table embedded in probes/stage492_certaut_gen.py (the
# table of CertAut.lean) and re-runs the symbolic search in the exact rule format of the Lean checker
# (C45Check.lean `runChk`):
#
# * symbolic terms: 'S' | ('X', r, k) | ('T', q, s) | ('@', f, x); metavariable kinds k: 0 plain, 1 top, 2 desc;
#   occurrences are independent (no identities; R48 review I1);
# * tokens (Lean `Tok`, encoded as Nat): 0 pure, 1 word, 2 step, 3 split, 4 unfold, 5 + 2i ctx i, 6 + 2i lem i;
# * an unfold child is desc (kind 2) iff its parent is top/desc and has the same state (the only chains R48's IH uses:
#   7 -> 7 and 8 -> 8); `lem` admits a pure prefix whose state is proved (L) or the desc metavariable X SELF 2 (the IH),
#   and every abstract pair it consumes must be one of the 34 reachable pairs;
# * strata (R48 §3.4): A r in {0, 2}, L = {6, 10}; B r = 7, L = {0, 2, 6, 10}, SELF = 7; C r = 8, L = {0, 2, 7, 6, 10},
#   SELF = 8; D r in {5, 9}, L = {0, 2, 7, 8, 6, 10}; SELF = 99 (none) in A and D. States 6 and 10 have no obligation.
#
# Every emitted proof is re-checked by `check` (a line-by-line Python twin of the Lean `runChk`) before emission.
# Also emitted: the M-bridge data for the multi-hole theorem (msig: the omega-state of each M state; rmask: the
# reachable pairs (M state, H(t^o)) as bitmasks).
#
# Emitted between `-- BEGIN c45data` / `-- END c45data`. Deterministic; single process; < 50 MB, < 10 s.
#
# Usage (from probes/): python3 -B stage494_c45_gen.py [--write | --emit | --check | --stats]
import os
import sys

import stage492_certaut_gen as G92

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', 'CombinatorCalculusPlayground', 'Universality', 'C45Data.lean')

D = G92.h_table()
NH = G92.NH
S0 = [k for k in range(NH) if G92.H_SORTS[k] == 0]
S1 = [k for k in range(NH) if G92.H_SORTS[k] == 1]
ACC, DEAD = 4, 11
NONE_SELF = 99
STRATA = [  # (name, states, L, SELF)
    ('A', (0, 2), (6, 10), NONE_SELF),
    ('B', (7,), (0, 2, 6, 10), 7),
    ('C', (8,), (0, 2, 7, 6, 10), 8),
    ('D', (5, 9), (0, 2, 7, 8, 6, 10), NONE_SELF),
]
CHUNK = 40          # obligations per decide


def hd(a, b):
    return D.get((a, b), 63)


def pairs():
    P = {(1, 10)}
    fr = [(1, 10)]
    while fr:
        nf = []
        for (q, s) in fr:
            for r in S0:
                for x in ((hd(q, r), hd(s, r)), (hd(r, q), hd(r, s))):
                    if x not in P:
                        P.add(x)
                        nf.append(x)
        fr = nf
    return sorted(P)


PAIRS = pairs()
PAIRSET = set(PAIRS)


def obligations(r):
    """(q, s, w) in the order of Lean's coverage check: minimal accepting words of d(r, q)."""
    out = []
    for (q, s) in PAIRS:
        q2 = hd(r, q)
        if q2 in (ACC, DEAD):
            continue
        for r1 in S0:
            q3 = hd(q2, r1)
            if q3 == ACC:
                out.append((q, s, (r1,)))
            elif q3 != DEAD:
                for r2 in S0:
                    q4 = hd(q3, r2)
                    if q4 == ACC:
                        out.append((q, s, (r1, r2)))
                    elif q4 != DEAD:
                        raise ValueError('word longer than 2')
    return out


# --- symbolic terms --------------------------------------------------------------------------------------------------
SS = ('@', 'S', 'S')


def lit(r, k):
    if r == 0:
        return 'S'
    if r == 2:
        return SS
    if r == 5:
        return ('@', 'S', SS)
    return ('X', r, k)


def app(*ts):
    t = ts[0]
    for u in ts[1:]:
        t = ('@', t, u)
    return t


def nT(e):
    if e == 'S' or e[0] == 'X':
        return 0
    if e[0] == 'T':
        return 1
    return nT(e[1]) + nT(e[2])


def st(e):
    if e == 'S':
        return 0
    if e[0] == 'X':
        return e[1]
    if e[0] == 'T':
        return 1
    return hd(st(e[1]), st(e[2]))


def spine(e):
    args = []
    while e != 'S' and e[0] == '@':
        args.append(e[2])
        e = e[1]
    return e, args[::-1]


def zap(e):
    if e == 'S' or e[0] == 'X':
        return e
    if e[0] == 'T':
        return lit(e[2], 0)
    return ('@', zap(e[1]), zap(e[2]))


def track(e, i):
    if e == 'S' or e[0] == 'X':
        return e
    if e[0] == 'T':
        return e if i == 0 else lit(e[2], 0)
    n = nT(e[1])
    if i < n:
        return ('@', track(e[1], i), zap(e[2]))
    return ('@', zap(e[1]), track(e[2], i - n))


def ckind(r, k, r2):
    return 2 if k in (1, 2) and r2 == r else 0


def ucases(r, k):
    def ch(r2):
        return lit(r2, ckind(r, k, r2))
    if r == 6:
        return [('@', SS, ch(0)), ('@', SS, ch(6))]
    if r == 7:
        return [('@', SS, ch(2)), ('@', SS, ch(7))]
    if r == 9:
        return [('@', 'S', ch(6))]
    if r == 8:
        return [('@', 'S', ch(x)) for x in (5, 7, 8, 9, 10)] + [('@', SS, ch(x)) for x in (5, 8, 9)]
    return []


def run(q, rs):
    for r in rs:
        q = hd(q, r)
    return q


def allowed(L, SELF, f):
    return nT(f) == 0 and (st(f) in L or f == ('X', SELF, 2))


def absT(L, SELF, u):
    if u == 'S' or u[0] == 'X':
        return None
    if u[0] == 'T':
        return (u[1], u[2])
    f, x = u[1], u[2]
    if nT(f) != 0 and nT(x) == 0:
        p = absT(L, SELF, f)
        return None if p is None else (hd(p[0], st(x)), hd(p[1], st(x)))
    if allowed(L, SELF, f) and nT(x) != 0:
        p = absT(L, SELF, x)
        if p is None or p not in PAIRSET:
            return None
        return (hd(st(f), p[0]), hd(st(f), p[1]))
    return None


def root(r, q, s, w):
    return app(lit(r, 1), ('T', q, s), *[lit(x, 0) for x in w])


# --- the Python twin of the Lean checker -----------------------------------------------------------------------------
PURE, WORD, STEP, SPLIT, UNFOLD = 0, 1, 2, 3, 4


def ctx_tok(i):
    return 5 + 2 * i


def lem_tok(i):
    return 6 + 2 * i


def apply(L, SELF, tok, e):
    """premises (list) or None: exactly Lean's `apply`"""
    if tok == PURE:
        return [] if nT(e) == 0 else None
    if tok == SPLIT:
        n = nT(e)
        return [track(e, i) for i in range(n)] if n >= 2 else None
    h, args = spine(e)
    if tok == WORD:
        if h != 'S' and h[0] == 'T' and all(nT(a) == 0 for a in args) and run(h[1], [st(a) for a in args]) == ACC:
            return []
        return None
    if tok == STEP:
        if h == 'S' and len(args) >= 3:
            a, b, d = args[:3]
            return [app(('@', ('@', a, d), ('@', b, d)), *args[3:])]
        return None
    if tok == UNFOLD:
        if h != 'S' and h[0] == 'X' and h[1] in (6, 7, 8, 9):
            return [app(c, *args) for c in ucases(h[1], h[2])]
        return None
    i = (tok - 5) // 2
    if i >= len(args):
        return None
    pre, m, post = args[:i], args[i], args[i + 1:]
    if tok % 2 == 1:   # ctx
        if nT(h) == 0 and all(nT(a) == 0 for a in pre) and all(nT(a) == 0 for a in post):
            return [m]
        return None
    f = app(h, *pre)
    if allowed(L, SELF, f) and nT(m) != 0:
        p = absT(L, SELF, ('@', f, m))
        if p is not None:
            return [app(('T', p[0], p[1]), *post)]
    return None


def check(L, SELF, toks, goals):
    gs = list(goals)
    for t in toks:
        if not gs:
            return False
        cs = apply(L, SELF, t, gs[0])
        if cs is None:
            return False
        gs = cs + gs[1:]
    return not gs


# --- the symbolic search (R48's symcert, in the checker's rule format) -----------------------------------------------
class Fail(Exception):
    pass


class Search:
    def __init__(self, L, SELF, budget=200000, maxdepth=60, maxsize=400):
        self.L, self.SELF = set(L), SELF
        self.memo = {}
        self.budget, self.maxdepth, self.maxsize = budget, maxdepth, maxsize

    def size(self, e):
        if e == 'S' or e[0] in ('X', 'T'):
            return 1
        return self.size(e[1]) + self.size(e[2])

    def prove(self, e, depth=0):
        """a proof tree (tok, [subtrees]) or None"""
        if nT(e) == 0:
            return (PURE, [])
        if e in self.memo:
            return self.memo[e]
        self.budget -= 1
        if self.budget < 0:
            raise Fail('budget')
        r = self.prove0(e, depth)
        self.memo[e] = r
        return r

    def prove_all(self, tok, cs, depth):
        subs = []
        for c in cs:
            p = self.prove(c, depth + 1)
            if p is None:
                return None
            subs.append(p)
        return (tok, subs)

    def prove0(self, e, depth):
        L, SELF = self.L, self.SELF
        k = nT(e)
        if k > 1:
            return self.prove_all(SPLIT, apply(L, SELF, SPLIT, e), depth)
        h, args = spine(e)
        if h != 'S' and h[0] == 'T':
            return (WORD, []) if apply(L, SELF, WORD, e) is not None else None
        if depth > self.maxdepth or self.size(e) > self.maxsize:
            return None
        i = [j for j, a in enumerate(args) if nT(a)][0]
        cs = apply(L, SELF, ctx_tok(i), e)
        if cs is not None:
            p = self.prove(cs[0], depth + 1)
            if p is not None:
                return (ctx_tok(i), [p])
        cs = apply(L, SELF, lem_tok(i), e)
        if cs is not None:
            p = self.prove(cs[0], depth + 1)
            if p is not None:
                return (lem_tok(i), [p])
        if h == 'S':
            cs = apply(L, SELF, STEP, e)
            return None if cs is None else self.prove_all(STEP, cs, depth)
        if h[0] == 'X' and h[1] in (6, 7, 8, 9):
            return self.prove_all(UNFOLD, apply(L, SELF, UNFOLD, e), depth)
        return None


def flatten(p, out=None):
    out = [] if out is None else out
    out.append(p[0])
    for c in p[1]:
        flatten(c, out)
    return out


def build():
    """per stratum: [(r, [(q, s, w, toks)])]; every proof re-checked"""
    res = []
    for name, rs, L, SELF in STRATA:
        per = []
        for r in rs:
            obs = []
            for (q, s, w) in obligations(r):
                srch = Search(L, SELF)
                p = srch.prove(root(r, q, s, w))
                if p is None:
                    raise ValueError('no proof for %r' % ((r, q, s, w),))
                toks = flatten(p)
                if not check(L, SELF, toks, [root(r, q, s, w)]):
                    raise ValueError('proof rejected by the checker twin %r' % ((r, q, s, w),))
                obs.append((q, s, w, toks))
            per.append((r, obs))
        res.append((name, L, SELF, per))
    return res


def m_bridge():
    """msig[m] = the omega-state of M state m; rmask[m] = bitmask of the H states H(t^o) of hole occurrences"""
    b = G92.build()
    md = lambda a, c: b.T[a][c]
    sig = {0: 0, 1: G92.OMEGA_STATE}
    changed = True
    while changed:
        changed = False
        for a in list(sig):
            for c in list(sig):
                v = md(a, c)
                if v not in sig:
                    sig[v] = hd(sig[a], sig[c])
                    changed = True
    assert len(sig) == b.N
    for a in range(b.N):
        for c in range(b.N):
            assert sig[md(a, c)] == hd(sig[a], sig[c])
    R = {(1, 1)}
    fr = [(1, 1)]
    while fr:
        nf = []
        for (m, q) in fr:
            for m2 in range(b.N):
                for x in ((md(m, m2), hd(q, sig[m2])), (md(m2, m), hd(sig[m2], q))):
                    if x not in R:
                        R.add(x)
                        nf.append(x)
        fr = nf
    for (m, q) in R:
        assert not b.acc[m] or q == ACC
    msig = [sig[m] for m in range(b.N)]
    rmask = [sum(1 << q for (m2, q) in R if m2 == m) for m in range(b.N)]
    return msig, rmask, len(R)


# --- emission -------------------------------------------------------------------------------------------------------
BEGIN = '-- BEGIN c45data (generated by probes/stage494_c45_gen.py --write; do not edit by hand)'
END = '-- END c45data'


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def emit(res, bridge):
    msig, rmask, nR = bridge
    out = [BEGIN]
    total = sum(len(obs) for _, _, _, per in res for _, obs in per)
    out.append('-- %d obligations; tokens: 0 pure, 1 word, 2 step, 3 split, 4 unfold, 5+2i ctx i, 6+2i lem i' % total)
    out.append('')
    for name, L, SELF, per in res:
        for r, obs in per:
            chunks = [obs[i:i + CHUNK] for i in range(0, len(obs), CHUNK)]
            out.append('-- stratum %s, state %d: %d obligations `(q, s, w, proof tokens)`, L = %s, SELF = %d'
                       % (name, r, len(obs), lean_list(L), SELF))
            for j, ch in enumerate(chunks):
                out.append('def obl%d_%d : List (Nat × Nat × List Nat × List Nat) := [' % (r, j))
                out.append(',\n'.join('  (%d, %d, %s, %s)' % (q, s, lean_list(w), lean_list(t))
                                      for q, s, w, t in ch) + ']')
                out.append('')
            out.append('def obl%d : List (Nat × Nat × List Nat × List Nat) := %s'
                       % (r, ' ++ '.join('obl%d_%d' % (r, j) for j in range(len(chunks)))))
            out.append('')
            for j in range(len(chunks)):
                out.append('theorem obl%d_chk_%d : checkObl %s %d %d obl%d_%d = true := by decide +kernel'
                           % (r, j, lean_list(L), SELF, r, r, j))
            out.append('')
            out.append('theorem obl%d_chk : checkObl %s %d %d obl%d = true := by' % (r, lean_list(L), SELF, r, r))
            if len(chunks) == 1:
                out.append('  simp only [obl%d, obl%d_chk_0]' % (r, r))
            else:
                out.append('  simp only [obl%d, checkObl_append, %s, Bool.and_self]'
                           % (r, ', '.join('obl%d_chk_%d' % (r, j) for j in range(len(chunks)))))
            out.append('')
            out.append('theorem obl%d_covers : covers %d obl%d = true := by decide +kernel' % (r, r, r))
            out.append('')
    out.append('/-- the omega-state (all holes in state 10) of each of the 40 M states. -/')
    out.append('def msig : List Nat := %s' % lean_list(msig))
    out.append('')
    out.append('/-- bit `q` of row `m`: some marked term with M value `m` has a hole occurrence `o` with H(t^o) = q '
               '(%d pairs). -/' % nR)
    out.append('def rmask : List Nat := %s' % lean_list(rmask))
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
    for name, L, SELF, per in res:
        for r, obs in per:
            lens = [len(t) for _, _, _, t in obs]
            print(name, r, len(obs), 'tokens min/max/sum', min(lens), max(lens), sum(lens))


def main(argv):
    res = build()
    if '--stats' in argv:
        stats(res)
        return 0
    blk = emit(res, m_bridge())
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
        print('c45data block', 'OK' if ok else 'DIFFERS')
        return 0 if ok else 1
    print('usage: stage494_c45_gen.py [--write | --emit | --check | --stats]')
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
