# Stage 399b helpers: term enumeration (all binary shapes x labellings) and the bounded forced march.
import itertools
from functools import lru_cache
from stage399_c26_lib import *
@lru_cache(None)
def shapes(n):
    if n == 1: return [None]
    out = []
    for k in range(1, n):
        for l in shapes(k):
            for r in shapes(n - k): out.append((l, r))
    return out
def fill(sh, it):
    if sh is None: return next(it)
    l = fill(sh[0], it); r = fill(sh[1], it); return app(l, r)
def terms(n, alpha):
    for sh in shapes(n):
        for labs in itertools.product(alpha, repeat=n):
            yield fill(sh, iter(labs))
def march(t, fuel=60, maxsize=400):
    for _ in range(fuel):
        h, args = spine(t)
        if h not in ('S', 'C'): return t
        u = head_step(t)
        if u is None: return t
        t = u
        if size(t) > maxsize: return None
    return None
def contains(t, s):
    if t == s: return True
    return isinstance(t, tuple) and (contains(t[1], s) or contains(t[2], s))
