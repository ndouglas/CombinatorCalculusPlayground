import os, sys, functools, resource
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage434_certs as C
sys.setrecursionlimit(20000)

@functools.lru_cache(maxsize=None)
def terms(n):
    if n == 1:
        return ('S',)
    return tuple(f'{f} {x if x == "S" else f"({x})"}' for k in range(1, n) for f in terms(k) for x in terms(n - k))

def round_ok(ystr):
    """(q, lsym) if round property with both slots, else (None, reason)"""
    try:
        ry, lsym = C.sym_round(ystr)
        C.slots(lsym)
    except ValueError as e:
        return None, str(e)[:40]
    return len(lsym), lsym

def size(t):
    return 1 if not isinstance(t, tuple) else size(t[1]) + size(t[2])

def nf(t, steps=3000, cap=5000):
    """leftmost-outermost normal form of a closed symbolic term, None if caps exceeded"""
    budget = [steps]
    def norm(t):
        # head reduce
        while True:
            h, a = C.sym_spine(t)
            if h == 'S' and len(a) >= 3:
                budget[0] -= 1
                if budget[0] < 0:
                    raise OverflowError
                t = C.sym_head_step(t)
                if size(t) > cap:
                    raise OverflowError
                continue
            break
        h, a = C.sym_spine(t)
        return C.sym_app(h, *[norm(x) for x in a]) if a else h
    try:
        return norm(t)
    except (OverflowError, RecursionError):
        return None

def show(t):
    if not isinstance(t, tuple):
        return t
    h, a = C.sym_spine(t)
    return ' '.join([h] + [x if not isinstance(x, tuple) else '(' + show(x) + ')' for x in a])

def peak_mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6  # macOS bytes
