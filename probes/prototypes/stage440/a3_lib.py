# a3: shared helpers -- a stack-based head stepper over a per-item hash-consed Store (one Store per item, dropped
# afterwards: the freeze/reset discipline), so a step creates ONE node (app y z) instead of rebuilding the spine.
import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage437_templates as T
import stage434_certs as C

class Machine:
    """state: head S and an argument stack (top = first argument)"""
    def __init__(self, st, u):
        self.st = st; self.S = st.atom('S'); self.stk = []
        self.head = self._unwind(u)

    def _unwind(self, u):
        nd = self.st.node
        while isinstance(nd[u], tuple):
            f, x = nd[u]; self.stk.append(x); u = f
        return u

    def args(self, k=None):
        s = self.stk
        if k is None:
            return s[::-1]
        return [s[-1 - i] for i in range(min(k, len(s)))]

    def step(self):
        if self.head != self.S or len(self.stk) < 3:
            return False
        s = self.stk
        x = s.pop(); y = s.pop(); z = s.pop()
        s.append(self.st.app(y, z)); s.append(z)
        self.head = self._unwind(x)
        return True

    def live(self, cap):
        seen, stack = set(), list(self.stk)
        nd = self.st.node
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            if len(seen) > cap:
                return cap + 1
            if isinstance(nd[u], tuple):
                stack.append(nd[u][0]); stack.append(nd[u][1])
        return len(seen)

def show_sym(t):
    if not isinstance(t, tuple):
        return t
    f, x = t[1], t[2]
    xs = show_sym(x)
    if isinstance(x, tuple):
        xs = '(' + xs + ')'
    return show_sym(f) + ' ' + xs

def render(st, u, memo, cap=10**9):
    """tower-compressed rendering: identical-layer chains f^k b as {f}^k[b]"""
    r = memo.get(u)
    if r is not None:
        return r
    nd = st.node[u]
    if not isinstance(nd, tuple):
        r = nd
    else:
        f, k, b = T._chain(st, u)
        if k >= 2:
            r = '{%s}^%d[%s]' % (render(st, f, memo), k, render(st, b, memo))
        else:
            a, x = nd
            xs = render(st, x, memo)
            if isinstance(st.node[x], tuple) and not (xs.startswith('{') and T._chain(st, x)[1] >= 2):
                xs = '(' + xs + ')'
            r = render(st, a, memo) + ' ' + xs
    if len(r) > cap:
        r = r[:cap] + '…'
    memo[u] = r
    return r
