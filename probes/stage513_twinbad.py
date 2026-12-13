# Stage 513: the table facts of TwinBad.lean (R59 §1.1 facts 3 and 8, §1.4(a)) -- the Python twin of
# CombinatorCalculusPlayground/Universality/TwinBad.lean.
#   BEKW (`HnfAut.tab`, parsed from HnfAut.lean by stage511's loader, d(a, b) = tab[a][b] % 35):
#     * towers U_0 = S, U_{m+1} = S U_m: st U_m = min(m, 5) (d(0, k) = k + 1 for k <= 3, d(0, 4) = d(0, 5) = 5);
#     * row 5 is constantly 10 (so st(S U_m b) = 10 for m >= 5);
#     * the st-chain (P, Q) -> (Q, d(P, Q)) from (s, d(beta, s)): after 7 steps it is (34, 34) for every beta, s (and
#       not after 6), and two chains of different lengths m != n that agree at all 35 start states have m, n >= 5.
#   `check(T)` returns the list of failed facts (empty = all hold); the tests perturb one entry and expect failure.
# Independence: the table is read from the Lean source independently, but `sep_failures` re-implements the Lean
# `sepCheck` loop (same bounds m <= 4, n <= 7), so it is a re-implementation, not an independent check. `sep_by_sets`
# is a second formulation (per-length sets of 35-vectors, pairwise disjointness, lengths up to 12 with no plateau
# shortcut); `check` requires both.
# CLI:  python3 probes/stage513_twinbad.py check
import sys
import stage511_twineq as E

USAGE = 'usage: stage513_twinbad.py check'
PLATEAU = 7          # the Lean `plateauCheck` length
SEP_MAX_SHORT = 4    # the Lean `sepCheck m` for m <= 4

def tower(m):
    t = 'S'
    for _ in range(m): t = E.app('S', t)
    return t

def chain(d, beta, s, m):
    p, q = s, d(beta, s)
    for _ in range(m): p, q = q, d(p, q)
    return (p, q)

def vec(d, beta, m):
    return tuple(chain(d, beta, s, m) for s in range(35))

def plateau_len(d):
    """The least L with chain(beta, s, L) = (34, 34) for every beta, s < 35 (None if none <= 20)."""
    for L in range(21):
        if all(chain(d, b, s, L) == (34, 34) for b in range(35) for s in range(35)): return L
    return None

def sep_failures(d):
    """Pairs (m, b1, n, b2), m <= 4, n <= PLATEAU, m != n, whose chains agree at all 35 start states."""
    out = []
    for m in range(SEP_MAX_SHORT + 1):
        for b1 in range(35):
            v = vec(d, b1, m)
            for n in range(PLATEAU + 1):
                if n == m: continue
                for b2 in range(35):
                    if vec(d, b2, n) == v: out.append((m, b1, n, b2))
    return out

def sep_by_sets(d, max_len=12):
    """Second formulation: for each length k <= max_len the set of chain vectors {vec(beta, k)}; every set for k <= 4
    must be disjoint from the set of every other length (no use of the plateau). Returns the offending (k, l) pairs."""
    sets = {k: {vec(d, b, k) for b in range(35)} for k in range(max_len + 1)}
    return [(k, l) for k in range(SEP_MAX_SHORT + 1) for l in range(max_len + 1) if l != k and sets[k] & sets[l]]

def check(T):
    fails = []
    d = lambda a, b: E.bd(T, a, b)
    if any(E.bst(T, tower(m)) != min(m, 5) for m in range(12)): fails.append('st U_m != min(m, 5)')
    if any(d(5, s) != 10 for s in range(35)): fails.append('row 5 not constantly 10')
    if plateau_len(d) != PLATEAU: fails.append('chain plateau length != %d' % PLATEAU)
    if sep_failures(d): fails.append('chain separation fails (a length <= 4 coincides with another length)')
    if sep_by_sets(d): fails.append('chain separation fails (set formulation)')
    return fails

def main(argv):
    if argv == ['check']:
        T = E.load_bekw()
        fails = check(T)
        print('plateau length', plateau_len(lambda a, b: E.bd(T, a, b)))
        print('OK' if not fails else 'FAIL: ' + '; '.join(fails))
        return 0 if not fails else 1
    print(USAGE, file=sys.stderr)
    return 2

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
