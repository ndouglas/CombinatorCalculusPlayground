# anti-unification (lgg) of hash-consed nodes in one Store; template-periodicity tests on a level-node sequence
from j10_lib import NATOMS


class LGG:
    """lgg DAG: id < NATOMS atoms; ('h', k) holes; ('a', l, r) apps -- interned to ints >= NATOMS"""
    def __init__(self, st, coarse=False):
        self.coarse = coarse
        self.st = st; self.T = {}; self.N = []; self.memo = {}; self.holes = {}

    def mk(self, key):
        i = self.T.get(key)
        if i is None:
            i = NATOMS + len(self.N); self.T[key] = i; self.N.append(key)
        return i

    def gen(self, a, b):
        """lgg of Store nodes a, b (iterative, memoised on the pair)"""
        st = self.st; memo = self.memo; stack = [(a, b)]
        while stack:
            x, y = stack[-1]
            if (x, y) in memo: stack.pop(); continue
            if x == y and x < NATOMS:
                memo[(x, y)] = x; stack.pop(); continue
            if self.coarse and x != y and contains(st, y, x, 200000):
                if (x, y) not in self.holes: self.holes[(x, y)] = len(self.holes)
                memo[(x, y)] = self.mk(('h', self.holes[(x, y)])); stack.pop(); continue
            if x >= NATOMS and y >= NATOMS:
                kl, kr = (st.L[x], st.L[y]), (st.R[x], st.R[y])
                todo = [k for k in (kl, kr) if k not in memo]
                if todo: stack.extend(todo); continue
                memo[(x, y)] = self.mk(('a', memo[kl], memo[kr])); stack.pop(); continue
            if (x, y) not in self.holes: self.holes[(x, y)] = len(self.holes)
            memo[(x, y)] = self.mk(('h', self.holes[(x, y)])); stack.pop()
        return memo[(a, b)]

    def node(self, i):
        return i if i < NATOMS else self.N[i - NATOMS]

    def size(self, i, memo=None):
        """skeleton leaves (holes count 1) as a tree, memoised"""
        memo = {} if memo is None else memo
        stack = [i]
        while stack:
            u = stack[-1]
            if u in memo: stack.pop(); continue
            n = self.node(u)
            if isinstance(n, int) or n[0] == 'h': memo[u] = 1; stack.pop(); continue
            todo = [c for c in n[1:] if c not in memo]
            if todo: stack.extend(todo); continue
            memo[u] = memo[n[1]] + memo[n[2]]; stack.pop()
        return memo[i]


def same_skeleton(g1, r1, g2, r2):
    """are lgg roots r1 (in g1) and r2 (in g2) equal up to a bijective renaming of holes?"""
    f, b = {}, {}; seen = set(); stack = [(r1, r2)]
    while stack:
        x, y = stack.pop()
        if (x, y) in seen: continue
        seen.add((x, y))
        nx, ny = g1.node(x), g2.node(y)
        if isinstance(nx, int) or isinstance(ny, int):
            if nx != ny: return False
            continue
        if nx[0] != ny[0]: return False
        if nx[0] == 'h':
            if f.setdefault(nx[1], ny[1]) != ny[1] or b.setdefault(ny[1], nx[1]) != nx[1]: return False
            continue
        stack.append((nx[1], ny[1])); stack.append((nx[2], ny[2]))
    return True


def contains(st, big, small, limit=2_000_000):
    """is Store node small a subterm (DAG reachable) of big?"""
    if big == small: return True
    seen = set(); stack = [big]
    while stack:
        u = stack.pop()
        if u == small: return True
        if u < NATOMS or u in seen: continue
        seen.add(u)
        if len(seen) > limit: return None
        stack.append(st.L[u]); stack.append(st.R[u])
    return False


def context_of(st, big, small):
    """the set of paths (as a frozenset, capped) of small inside big (tree), None if too many"""
    out = []; stack = [(big, '')]
    while stack:
        u, p = stack.pop()
        if u == small: out.append(p); continue
        if u < NATOMS: continue
        if len(out) > 64 or len(stack) > 100000: return None
        stack.append((st.L[u], p + 'L')); stack.append((st.R[u], p + 'R'))
    return out
