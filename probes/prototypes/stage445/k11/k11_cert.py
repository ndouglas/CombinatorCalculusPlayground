# k11_cert: Y-certification (C32 branch (a)) with the latent rule, bounded recursion.
#   cert(u): u has no unapplied Y -> True; u latent (0 live copies) -> True (latent development, J10 §D);
#   else head-reduce u (marked, Y unmarked at the head); if at some step the head is S and every LIVE carrying stack
#   entry is (recursively) certified -> True (P = the head part holds no unapplied Y since every stack entry is an
#   argument; latent entries are certified).  An hnf: every carrying argument certified.
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/k11')
from k11_lib import *

class Cert:
    def __init__(self, st, sub, nsteps=3000, cands=3):
        self.st = st; self.sub = sub; self.n = nsteps; self.cands = cands; self.live = {}; self.memo = {}

    def lv(self, u):
        r = self.live.get(u)
        if r is None:
            r = counts(self.st, u)[1] if self.st.UA[u] else 0
            self.live[u] = r
        return r

    def candidates(self, t):
        """head run of t; returns ('hnf', live args) | ('Ybare',) | ('div', [live-entry tuples at the steps where the
        number of live entries is minimal, up to self.cands distinct])"""
        st = self.st; UA = st.UA
        h, a = st.spine(t)
        stk = list(a); live = [self.lv(x) > 0 for x in stk]; nl = sum(live)
        yh, ya = st.spine(self.sub)
        best = None; outs = []
        k = 0
        while k < self.n:
            if h == Y:
                if not stk: return ('Ybare',)
                for x in ya: stk.append(x); live.append(False)
                h = yh; continue
            if h != S: return ('vhead', tuple(x for x, l in zip(stk, live) if l))
            if len(stk) < 3: return ('hnf', tuple(x for x, l in zip(stk, live) if l))
            if best is None or nl < best:
                best = nl; outs = []
            if nl == best and len(outs) < self.cands:
                outs.append(tuple(x for x, l in zip(stk, live) if l))
                if nl == 0: return ('div', outs)
            x = stk.pop(); y = stk.pop(); z = stk.pop()
            nl -= live.pop() + live.pop() + live.pop()
            for node in (st.app(y, z), z) + tuple(st.spine(x)[1]):
                f = self.lv(node) > 0; stk.append(node); live.append(f); nl += f
            h = st.spine(x)[0]; k += 1
        return ('div', outs)

    def cert(self, u, depth):
        if u == Y: return False
        if not self.st.UA[u] or self.lv(u) == 0: return True
        if depth <= 0: return False
        key = (u, depth)
        if key in self.memo: return self.memo[key]
        self.memo[key] = False
        c = self.candidates(u)
        if c[0] in ('hnf', 'vhead'):
            r = all(self.cert(x, depth - 1) for x in c[1])
        elif c[0] == 'Ybare': r = False
        else:
            r = any(all(self.cert(x, depth - 1) for x in ents) for ents in c[1])
        self.memo[key] = r
        return r
