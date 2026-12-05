# k11: shared helpers (reuses the stage444 probe + j10_lib). Scratch only.
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/j10')
from j10_lib import *          # noqa
from j10_live import counts    # noqa

T6321 = 'S (S S S) (S S) (S (S S)) S'


class Abbr:
    """decompile hash-consed terms into G / M_k notation (G = S S Y, M_0 = S Y G, M_{k+1} = G M_k)"""
    def __init__(self, st, K=80, extra=None):
        self.st = st
        self.G = st.parse('S S Y'); self.M = [st.parse('S Y (S S Y)')]
        for i in range(K): self.M.append(st.app(self.G, self.M[-1]))
        self.tab = {self.G: 'G'}
        for i, m in enumerate(self.M): self.tab[m] = 'M%d' % i
        for k, v in (extra or {}).items(): self.tab[k] = v

    def show(self, u, cap=400):
        st = self.st; out = []
        def go(t, paren):
            if len(out) > cap: return
            if t in self.tab: out.append(self.tab[t]); return
            if t < NATOMS: out.append(['S', 'v0', 'Y', 'v1'][t]); return
            if paren: out.append('(')
            go(st.L[t], False); out.append(' '); go(st.R[t], True)
            if paren: out.append(')')
        with D._deep(): go(u, False)
        s = ''.join(out)
        return s if len(s) <= cap else s[:cap] + '...'
