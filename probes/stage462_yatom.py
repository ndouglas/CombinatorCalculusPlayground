# Stage 462, Task 1: the yatom phase abstraction (docs/rta97-r28-recon-2026-12-08.md; notes §54).
#
# Promotes R28's scratch (probes/prototypes/stage462/phi2.py, PhiAbsY) to a tested probe.
#
# R28's finding [measured]: at K = 4 a y deeper than K - 1 is truncated by stage461_phase.PhiAbs.
# y13 = S (S (S (S S) S)) S becomes S (* *) S, so the round configuration `y E` (y applied to the next engine) shares its value with
# `S (S S) S E` and `S (S y) S E`, whose rounds give the stream 2 and 4 items where `y E` gives 3. The uniform
# completion then links the phases: the Stage 461 y13 / yU09 merges. Naming y exactly removes the collision.
#
# * `PhiAbsY(K, thr, per, ys, mode, M, q, y, extra)`: PhiAbs plus
#     - every non-leaf subterm of y is valued ('Y', i, v): i its index in y's subterm table, v its PhiAbs value;
#     - an application of two y-subterms (or S) that composes a y-subterm keeps the tag; when the composite is y itself
#       the value is the atom 'y' (and, for `extra` terms, the composite extra[i - 1] is the atom ('y', i));
#     - any other application unwraps the tags and applies PhiAbs;
#     - `cut` keeps the atoms 'y' and ('y', i) whole and truncates everything else (pairs headed by 'y' included).
#   Still a homomorphism into a finite algebra (|subterms(y)| + |extra| new values), hence a deterministic automaton.
#   Variants (`make`, `factory`):
#     'base'    stage461_phase.PhiAbs (the Stage 461 rung);
#     'yatom'   PhiAbsY with no extra atoms;
#     'ysatom'  PhiAbsY with y's first lo-reducts (`lo_reducts`) as exact atoms (for a reducible y, e.g. y27).
#   The engine rule sees y as 'y': `ys` is computed by `yset_y`, i.e. with the same class.
# * `factory(variant)` -> f(y, q, K, M, mode): the `abstraction` argument of stage461_phase.phase_separate /
#   uniform_build / uniform_rows. Soundness never depends on the abstraction: those report 'separated' only after
#   stage447_sep.check accepted the certificate on the exact pair.
# * CLI (from probes/), JSON lines on stdout (stage461_phase's CLI with a variant):
#     pair Y J1.B1~J2.B2 VARIANT [K [M [MODE]]]
#     uniform Y K M VARIANT
#
# Port deviation from phi2.py: phi2's cut returned every value whose first component is 'y' uncut, so a pair
# ('y', v) escaped the depth-K truncation and y (y (... (y x))) had unboundedly many values. Here only the atoms
# 'y' and ('y', i) (i an int) are kept whole.
import json
import sys

import stage447_sep as P
import stage461_phase as Z

VARIANTS = ('base', 'yatom', 'ysatom')


def _sub_table(y, extra=()):
    """(pairs, roots): pairs maps (left id, right id) -> the subterm index (ids are 'S' or an index), over y and the
    `extra` terms; roots maps y's index to 'y' and extra[i]'s index to ('y', i + 1) (the first atom wins)"""
    idx, pairs = {}, {}

    def go(t):
        if t == P.S:
            return 'S'
        if t in idx:
            return idx[t]
        left, right = go(t[0]), go(t[1])
        i = idx[t] = len(idx)
        pairs[(left, right)] = i
        return i
    roots = {}
    if y != P.S:
        roots[go(y)] = 'y'
    for i, z in enumerate(extra):
        if z != P.S:
            roots.setdefault(go(z), ('y', i + 1))
    return pairs, roots


def _is_yatom(v):
    return v == 'y' or (isinstance(v, tuple) and len(v) == 2 and v[0] == 'y' and isinstance(v[1], int))


class PhiAbsY(Z.PhiAbs):
    """stage461_phase.PhiAbs with y (and the `extra` terms) named exactly"""

    def __init__(self, K, thr, per, ys, mode='n', M=2, q=3, y=None, extra=()):
        super().__init__(K, thr, per, ys, mode, M, q)
        if y is None:
            raise ValueError('PhiAbsY: y is required')
        self.pairs, self.roots = _sub_table(y, extra)

    @staticmethod
    def _id(v):
        if v == 'S':
            return 'S'
        if isinstance(v, tuple) and v[0] == 'Y':
            return v[1]
        return None

    @staticmethod
    def _unwrap(v):
        return v[2] if isinstance(v, tuple) and v[0] == 'Y' else v

    def app(self, p, q):
        li, ri = self._id(p), self._id(q)
        if li is not None and ri is not None:
            k = self.pairs.get((li, ri))
            if k is not None:
                if k in self.roots:
                    return self.roots[k]
                return ('Y', k, super().app(self._unwrap(p), self._unwrap(q)))
        return super().app(self._unwrap(p), self._unwrap(q))

    def cut(self, v, k):
        if k == 0:
            return '*'
        if _is_yatom(v):
            return v
        return super().cut(v, k)


def lo_reducts(y, nred=6):
    """y's first nred - 1 leftmost-outermost reducts (fewer if y normalises)"""
    out, x = [], y
    for _ in range(nred - 1):
        p = P.lo_path(x)
        if p is None:
            break
        x = P.step_at(x, p)
        out.append(x)
    return out


def yset_y(y, K, per=4, nred=6, extra=()):
    """stage461_phase.yset under PhiAbsY: the values of y and its first lo-reducts, no engine rule"""
    ab = PhiAbsY(K, 1, per, (), 'n', per // 2, 0, y=y, extra=extra)
    memo = {}

    def av(z):
        if z == P.S:
            return ab.leaf()
        r = memo.get(z)
        if r is None:
            r = memo[z] = ab.app(av(z[0]), av(z[1]))
        return r
    return {av(x) for x in [y] + lo_reducts(y, nred)}


def make(variant, y, q, K, M, mode='n'):
    """the abstraction of `variant` for y (stage461_phase's parameters: thr = 1, per = 2M)"""
    if variant == 'base':
        return Z.phiabs(y, q, K, M, mode)
    if variant == 'yatom':
        return PhiAbsY(K, 1, 2 * M, yset_y(y, K, 2 * M), mode, M, q, y=y)
    if variant == 'ysatom':
        ex = lo_reducts(y)
        return PhiAbsY(K, 1, 2 * M, yset_y(y, K, 2 * M, extra=ex), mode, M, q, y=y, extra=ex)
    raise ValueError('variant must be one of %r, got %r' % (VARIANTS, variant))


def factory(variant):
    """f(y, q, K, M, mode) -> make(variant, ...): stage461_phase's `abstraction` argument"""
    if variant not in VARIANTS:
        raise ValueError('variant must be one of %r, got %r' % (VARIANTS, variant))
    if variant == 'base':
        return Z.phiabs

    def f(y, q, K, M, mode='n'):
        return make(variant, y, q, K, M, mode)
    f.variant = variant
    return f


# --- CLI ------------------------------------------------------------------------------------------------------------
def _show(v):
    return v if v is None else str(v)


def main(argv):
    if argv and argv[0] == 'pair' and 4 <= len(argv) <= 7:
        yname, lab, variant = argv[1], argv[2], argv[3]
        K = int(argv[4]) if len(argv) > 4 else 4
        M = int(argv[5]) if len(argv) > 5 else 2
        mode = argv[6] if len(argv) > 6 else 'n'
        k = Z.kernel_y(yname)
        t, u = Z.engine_row(yname, lab)
        r = Z.phase_separate(t, u, k.term, k.q, K=K, M=M, mode=mode, abstraction=factory(variant))
        print(json.dumps(dict(y=yname, lab=lab, variant=variant, K=K, M=M, mode=mode, q=k.q, verdict=r.verdict,
                              checked=True if r.verdict == 'separated' else None, states=r.states, trans=r.trans,
                              reach=r.reach, v1=_show(r.v1), v2=_show(r.v2), reason=r.reason), sort_keys=True),
              flush=True)
    elif len(argv) == 5 and argv[0] == 'uniform':
        yname, K, M, variant = argv[1], int(argv[2]), int(argv[3]), argv[4]
        res = Z.uniform_rows(yname, K, M, abstraction=factory(variant))
        for r in res:
            print(json.dumps(dict(y=yname, variant=variant, K=K, M=M, n=r.n, p=r.p, lab=r.lab, verdict=r.verdict,
                                  checked=r.checked, v1=_show(r.v1), v2=_show(r.v2)), sort_keys=True), flush=True)
        nsep = sum(1 for r in res if r.verdict == 'separated')
        print(json.dumps(dict(y=yname, variant=variant, K=K, M=M, rows=len(res), separated=nsep), sort_keys=True),
              flush=True)
    else:
        raise SystemExit('usage: pair Y J1.B1~J2.B2 VARIANT [K [M [MODE]]] | uniform Y K M VARIANT')


if __name__ == '__main__':
    main(sys.argv[1:])
