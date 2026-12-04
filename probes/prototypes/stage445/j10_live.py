# copies of unapplied Y (as a tree) and LIVE copies: not the 1st/2nd argument of an S-spine with >= 3 arguments
# (a 'latent-applied' copy: one contraction of that redex puts it in function position)
from j10_lib import NATOMS, S, Y


def counts(st, u, CAP=1 << 40):
    memo = {}
    stack = [u]
    while stack:
        x = stack[-1]
        if x in memo: stack.pop(); continue
        if x < NATOMS or not st.UA[x]: memo[x] = (0, 0); stack.pop(); continue
        h, a = st.spine(x); args = a[::-1]
        todo = [z for z in args if z >= NATOMS and z not in memo]
        if todo: stack.extend(todo); continue
        cp = lv = 0
        n = len(args)
        for i, z in enumerate(args):
            if z == Y:
                cp += 1
                if not (h == S and n >= 3 and i < 2): lv += 1
            elif z >= NATOMS:
                cp += memo[z][0]; lv += memo[z][1]
        memo[x] = (min(cp, CAP), min(lv, CAP)); stack.pop()
    return memo[u] if u >= NATOMS else ((1, 1) if u == Y else (0, 0))
