# Independent "exact" stream semantics with concrete engine/W parameters (from the Lean lemmas, not from d4_inv):
#   F(j+1,b)  ->h* F(j,b) l(F(j,b), W(b,F(j,b)))                  saw2F_round
#   F(0,b)    ->h  F(b+2,b+1) ->h* F(b+1,b+1) l(.., W(b+1, ..))      saw2F_reset + saw2F_round (= saw2F_round_any)
#   W(m+1,Z)  ->h* Z l(Z, W(m,Z))                                  saw2W_succ
#   W(0,Z)    ->h* Z [y(SSy)Z, yZ(y(SSy)Z)]                         saw2W_zero
import sys
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_lib import *
app, spine, hstep = C.sym_app, C.sym_spine, C.sym_head_step

def Fa(j, b): return f'F{j}_{b}'
def Wa(m, j, b): return f'W{m}_{j}_{b}'
def parse_atom(a):
    if a.startswith('F'):
        j, b = a[1:].split('_'); return ('F', int(j), int(b))
    if a.startswith('W'):
        m, j, b = a[1:].split('_'); return ('W', int(m), int(j), int(b))
    return None

class Exact:
    def __init__(self, ystr, lsym, fuel=200, scap=4000):
        self.ys = ystr; self.y = C.sym_parse(ystr); self.l = lsym; self.q = len(lsym); self.L = 2 * self.q + 4
        self.fuel, self.scap = fuel, scap; self.memo = {}
    def lof(self, Z, W):
        return [C.rename(s, {'v0': Z, 'v1': W}) for s in self.l]
    def unfold(self, atom):
        p = parse_atom(atom)
        if p[0] == 'F':
            _, j, b = p
            if j == 0:
                j, b = b + 2, b + 1   # reset
            Z1 = Fa(j - 1, b)
            return Z1, self.lof(Z1, Wa(b, j - 1, b))
        _, m, j, b = p
        Z = Fa(j, b)
        if m >= 1:
            return Z, self.lof(Z, Wa(m - 1, j, b))
        a = app(self.y, app('S', 'S', self.y), Z)
        return Z, [a, app(self.y, Z, a)]
    def kind(self, t):
        for _ in range(self.fuel):
            h, a = spine(t)
            if h != 'S':
                return ('div', h, a)
            if len(a) <= 2:
                return ('hnf', len(a), a)
            t = hstep(t)
            if size(t) > self.scap:
                return None
        return None
    def stream_items(self, head, args, L):
        out = list(reversed(args))
        while len(out) < L:
            head, items = self.unfold(head)
            out += list(reversed(items))
        return out[:L]
    def typ(self, t, d):
        key = (t, d)
        if key in self.memo: return self.memo[key]
        k = self.kind(t)
        if k is None: r = '?'
        elif k[0] == 'hnf':
            r = ('h', k[1]) if d == 0 else ('h', k[1], tuple(self.typ(x, d - 1) for x in k[2]))
        else:
            r = 'D' if d == 0 else ('D', tuple(self.typ(x, d - 1) for x in self.stream_items(k[1], k[2], self.L)))
        self.memo[key] = r
        return r

def match(e, s):
    """exact type e is an element of the symbolic single type s (s may contain '?', nested sets)"""
    if s == '?' or e == '?':
        return True
    if s == 'D' or e == 'D':
        return isinstance(e, (str, tuple)) and (e == s or (e == 'D' and s[0] == 'D') or (s == 'D' and e[0] == 'D'))
    if e[0] != s[0]: return False
    if e[0] == 'h':
        if e[1] != s[1]: return False
        if len(e) == 2 or len(s) == 2: return True
        return all(match(a, b) for a, b in zip(e[2], s[2]))
    return all(member(a, B) for a, B in zip(e[1], s[1]))

def member(e, S):
    return any(match(e, s) for s in S)

def has_unknown(e):
    if e == '?': return True
    if isinstance(e, tuple):
        return any(has_unknown(x) for x in e[1:] if isinstance(x, (tuple, str)) and x != e[0])
    return False

# concrete S-terms for the parametrised atoms
def tower(n, x):
    for _ in range(n):
        x = app('S', 'S', x)
    return x
SAWC = app('S', app('S', 'S'), app('S', 'S'))
def concrete(t, y):
    if isinstance(t, tuple):
        return ('app', concrete(t[1], y), concrete(t[2], y))
    p = parse_atom(t) if t != 'S' else None
    if p is None: return t
    if p[0] == 'F':
        return app(tower(p[1], SAWC), tower(p[2] + 1, SAWC), y)
    return app(tower(p[1], SAWC), y, concrete(Fa(p[2], p[3]), y))
