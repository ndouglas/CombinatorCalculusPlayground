# i9: residual tracking of one marked inert subterm Y along the head reduction of a head-divergent S-term.
# Stack (Krivine-style) machine: the term is head(h) applied to the stack entries; stack[0] = LAST argument
# (the bottom), stack[-1] = first argument.  A head step S x y z ... -> x z (y z) ... pops x, y, z (top three),
# pushes (y z) at index L-3, z at L-2, then x's spine args (last arg first) and sets the head to head(x).
# Entries are immutable; an entry created at step k at index i is PERMANENT iff no later step pops it, i.e.
# min_{k'>k} L_{k'} >= i + 4 (L = stack length before the step).  This is the project's permanent-item notion
# (Lean: the item c of a `Round`; the q = m - 3 heuristic of `permanent_items`).
# The marked occurrence: the subterm at position p of t (a pure-S normal form, at an unapplied = right-child
# position) is replaced by the atom Y; when a Y-residual reaches the head with arguments it is UNMARKED (replaced by
# the real subterm, which then fires as S-redex) -- so the marked run is exactly the real head reduction of t, and the
# Y atoms are exactly the residuals of the occurrence that have not been consumed at the head.
S, V0, Y, V1, NATOMS = 0, 1, 2, 3, 4
NAMES = ['S', 'v0', 'Y', 'v1']


class Store:
    __slots__ = ('L', 'R', 'APP', 'UA', 'SZ')

    def __init__(self):
        self.L = [None] * NATOMS
        self.R = [None] * NATOMS
        self.APP = {}
        self.UA = [False, False, True, False]   # does Y occur unapplied in the node (Y itself: yes)
        self.SZ = [1, 1, 1, 1]

    def app(self, a, b):
        k = (a, b)
        i = self.APP.get(k)
        if i is None:
            i = len(self.L)
            self.APP[k] = i
            self.L.append(a); self.R.append(b)
            self.UA.append((a != Y and self.UA[a]) or self.UA[b])
            self.SZ.append(min(self.SZ[a] + self.SZ[b], 1 << 62))
        return i

    def parse(self, s):
        toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
        pos = [0]

        def atom():
            tk = toks[pos[0]]; pos[0] += 1
            if tk == '(':
                t = expr(); pos[0] += 1; return t
            return NAMES.index(tk)

        def expr():
            t = atom()
            while pos[0] < len(toks) and toks[pos[0]] != ')':
                t = self.app(t, atom())
            return t
        return expr()

    def spine(self, t):
        a = []
        L, R = self.L, self.R
        while t >= NATOMS:
            a.append(R[t]); t = L[t]
        return t, a          # head, args LAST-FIRST (a[0] = last argument)

    def show(self, t, cap=200):
        out = []

        def go(t, paren):
            if len(out) > cap: return
            if t < NATOMS: out.append(NAMES[t]); return
            if paren: out.append('(')
            go(self.L[t], False); out.append(' '); go(self.R[t], True)
            if paren: out.append(')')
        go(t, False)
        s = ''.join(out)
        return s if len(s) <= cap else s[:cap] + '...'

    def is_nf(self, t):
        """pure-S (no v0, no Y) normal form?"""
        h, a = self.spine(t)
        if h != S or len(a) > 2: return False
        return all(self.is_nf(x) for x in a)

    def has_atom(self, t, at, memo=None):
        if memo is None: memo = {}
        if t == at: return True
        if t < NATOMS: return False
        r = memo.get(t)
        if r is None:
            r = self.has_atom(self.L[t], at, memo) or self.has_atom(self.R[t], at, memo); memo[t] = r
        return r


def positions(st, t):
    """unapplied positions (right children) of t holding a pure-S normal form; returns [(path, node, depth)]"""
    out = []

    def go(u, path):
        if u < NATOMS: return
        r = st.R[u]
        if st.is_nf(r):
            out.append((path + 'R', r, len(path) + 1))
        go(st.L[u], path + 'L'); go(r, path + 'R')
    go(t, '')
    return out


def replace_at(st, t, path, new):
    if not path: return new
    if path[0] == 'L': return st.app(replace_at(st, st.L[t], path[1:], new), st.R[t])
    return st.app(st.L[t], replace_at(st, st.R[t], path[1:], new))


def classify_item(st, c):
    """exposure shape of an item c holding an unapplied Y: the shallowest unapplied Y occurrence (BFS), shape of its
    parent spine: E0 (c == Y), E1 (S Y ...), E2 (S a Y), R (S a b Y ..: Y is an argument of an S-redex),
    A (argument of a non-S head or deeper), plus the BFS depth"""
    if c == Y: return 'E0', 0
    from collections import deque
    q = deque([(c, 0)]); seen = set()
    while q:
        u, d = q.popleft()
        if u < NATOMS or u in seen or not st.UA[u]: continue
        seen.add(u)
        h, a = st.spine(u)
        args = a[::-1]
        for j, x in enumerate(args):
            if x == Y:
                if h == S and j == 0: return 'E1', d
                if h == S and j == 1: return 'E2', d
                if h == S: return 'R', d
                return 'A', d
        for x in args: q.append((x, d + 1))
    return '?', -1


def run(st, t, yreal, N=3000):
    """head-reduce the marked term t for up to N S-steps.  Returns dict with the per-step trace (lists) and the
    creation log of unapplied-Y entries."""
    UA = st.UA
    h, a = st.spine(t)
    stk = list(a)                       # stk[0] = last arg
    ua = [UA[x] for x in stk]
    born = [-1] * len(stk)
    chan = ['init'] * len(stk)
    # prefix structures: deepest ua index among 0..i, count of ua among 0..i
    pdeep = []; pcnt = []; ptop = []
    for i, f in enumerate(ua):
        prev_d = pdeep[-1] if pdeep else -1
        prev_c = pcnt[-1] if pcnt else 0
        prev_t = ptop[-1] if ptop else -1
        pdeep.append(prev_d if prev_d >= 0 else (i if f else -1))
        pcnt.append(prev_c + (1 if f else 0))
        ptop.append(i if f else prev_t)
    created = [(-1, i, 'init', stk[i]) for i in range(len(stk)) if ua[i]]
    Ls, D, T, C, roles = [], [], [], [], []
    unmarks = 0
    stop = 'cap'
    yreal_h, yreal_a = st.spine(yreal)

    def push(x, f, k, ch):
        i = len(stk)
        stk.append(x); ua.append(f); born.append(k); chan.append(ch)
        prev_d = pdeep[-1] if pdeep else -1
        pdeep.append(prev_d if prev_d >= 0 else (i if f else -1))
        pcnt.append((pcnt[-1] if pcnt else 0) + (1 if f else 0))
        ptop.append(i if f else (ptop[-1] if ptop else -1))
        if f: created.append((k, i, ch, x))

    def pop():
        pdeep.pop(); pcnt.pop(); ptop.pop(); born.pop(); chan.pop(); ua.pop()
        return stk.pop()
    k = 0
    while k < N:
        if h == Y:
            if not stk: stop = 'Ybare'; break
            # unmark: the residual is consumed at the head; the real nf takes its place
            for x in yreal_a: push(x, False, k, 'yreal')
            h = yreal_h; unmarks += 1
            continue
        if h != S:
            stop = 'v0head'; break
        L = len(stk)
        if L < 3:
            stop = 'hnf'; break
        Ls.append(L)
        D.append(pdeep[-1] if pdeep else -1)
        T.append(ptop[-1] if ptop else -1)
        C.append(pcnt[-1] if pcnt else 0)
        fx, fy, fz = ua[L - 1], ua[L - 2], ua[L - 3]
        x = pop(); y = pop(); z = pop()
        roles.append((fx, fy, fz, x == Y, y == Y, z == Y))
        yz = st.app(y, z)
        push(yz, UA[yz], k, 'yz')
        push(z, UA[z], k, 'z')
        hx, ax = st.spine(x)
        for arg in ax:
            push(arg, UA[arg], k, 'x')
        h = hx
        k += 1
    return dict(Ls=Ls, D=D, T=T, C=C, roles=roles, created=created, stop=stop, steps=k, unmarks=unmarks,
                final_len=len(stk), stk_final=list(stk), h_final=h, final_cnt=(pcnt[-1] if pcnt else 0) + (1 if h == Y else 0))


def analyse(st, res, margin_frac=0.8):
    Ls = res['Ls']; n = len(Ls)
    INF = 1 << 60
    # SMn[k] = min L_{k'} over k' > k (steps after step k); SM[k] = min over k' >= k
    SMn = [INF] * (n + 1)
    for k in range(n - 1, -1, -1):
        SMn[k] = min(SMn[k + 1], Ls[k]) if k + 1 <= n else Ls[k]
    # SMn as defined: SMn[k] = min(L_k..)  -> rename
    SM = SMn                      # SM[k] = min_{k' >= k} L_{k'}
    def perm(kc, i):
        nxt = kc + 1
        return (SM[nxt] if nxt <= n else INF) >= i + 4
    hold = None; ent = None
    for (kc, i, ch, node) in res['created']:   # in creation order
        if perm(kc, i):
            hold = kc + 1; ent = (kc, i, ch, node); break
    out = {'steps': res['steps'], 'stop': res['stop'], 'unmarks': res['unmarks']}
    # absorbed: count==0 at some step and head not Y thereafter
    absorbed = None
    for k, c in enumerate(res['C']):
        if c == 0: absorbed = k; break
    if hold is not None:
        kc, i, ch, node = ent
        shape, sd = classify_item(st, node)
        fs = res['stk_final']
        out['still_there'] = (i < len(fs) and fs[i] == node)
        out.update(outcome='exposed', hold=hold, chan=ch, idx=i, shape=shape, shape_depth=sd,
                   late=hold > margin_frac * n, item_size=st.SZ[node])
        kk = min(max(kc, 0), n - 1) if n else 0
        out['copies'] = res['C'][kk] if n else 0
    elif absorbed is not None:
        out.update(outcome='absorbed', absorbed=absorbed)
    elif n == 0:
        out.update(outcome='nostep')
    else:
        out.update(outcome='held')
    # measures along the pre-exposure steps
    lim = hold if hold is not None else (absorbed if absorbed is not None else n)
    lim = max(0, min(lim, n))
    E = []; B_ = []; TopD = []; TopU = []; Cn = []; root = []
    for k in range(lim):
        d = res['D'][k]
        if d < 0: break
        B = SM[k] - 3
        E.append(d - B); B_.append(B); TopD.append(Ls[k] - 1 - d); TopU.append(Ls[k] - 1 - res['T'][k])
        Cn.append(res['C'][k]); root.append(Ls[k] == SM[k])
    def mono(seq):
        inc = sum(1 for u, v in zip(seq, seq[1:]) if v > u)
        dec = sum(1 for u, v in zip(seq, seq[1:]) if v < u)
        return inc, dec
    out['pre'] = len(E)
    out['E_min'] = min(E) if E else None
    out['E_max'] = max(E) if E else None
    out['E_incdec'] = mono(E)
    out['TopD_incdec'] = mono(TopD)
    out['TopU_incdec'] = mono(TopU)
    out['C_incdec'] = mono(Cn)
    Eroot = [e for e, r in zip(E, root) if r]
    out['Eroot'] = Eroot[:60]
    out['Eroot_incdec'] = mono(Eroot)
    out['nroot'] = sum(root)
    out['E0_seen'] = (0 in E)
    # first step at which the deepest ua entry is the bottom (Lemma R predicts exposure after it)
    out['E0_first'] = E.index(0) if 0 in E else None
    # role statistics pre-exposure: which role carried the deepest residual when it was consumed
    out['nperm'] = sum(1 for k in range(1, n) if SM[k] > SM[k - 1])
    out['slope'] = round((Ls[-1] - Ls[n // 2]) / max(1, n - n // 2), 3) if n > 4 else None
    return out
