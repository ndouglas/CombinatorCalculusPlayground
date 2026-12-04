# Depth-k Berarducci-type comparison of W(0,y,Z) vs W(1,y,Z') (a sound, conversion-invariant separation test).
# Types: '?' (unknown, wildcard), ('h', n, args) (S-hnf with n<=2 args), ('D', stream) (atom-headed; stream = tuple
# of per-position frozensets of depth-(k-1) types, top-down, truncated to L positions).
import sys, json, time, itertools, functools
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_lib import *
sym_app, sym_spine = C.sym_app, C.sym_spine
ATOMS = ('Z', 'W0', 'Wp')
import os
FUEL, SCAP = int(os.environ.get("D4FUEL", "200")), 4000
ORACLE = os.environ.get("D4ORACLE") == "1"

def kind(t):
    for _ in range(FUEL):
        h, a = sym_spine(t)
        if h in ATOMS:
            return ('div', h, a)
        if len(a) <= 2:
            return ('hnf', len(a), a)
        t = C.sym_head_step(t)
        if size(t) > SCAP:
            return None
    return None

ORACLE2 = os.environ.get("D4ORACLE2") == "1"
PFUEL = int(os.environ.get("D4PFUEL", "400"))
@functools.lru_cache(maxsize=20000)
def pkind(t):
    """UNSOUND oracle: head-reduce up to PFUEL steps; if the head stays S, the spine items above the minimum spine
    length seen over the last half of the run are taken as permanent (apps order)."""
    spines = []
    for i in range(PFUEL):
        h, a = sym_spine(t)
        if h in ATOMS:
            return None  # handled by kind with more fuel; keep wildcard
        if len(a) <= 2:
            return ('hnf',)
        spines.append(len(a))
        t = C.sym_head_step(t)
        if size(t) > 20000:
            break
    h, a = sym_spine(t)
    if h != 'S' or len(a) <= 2:
        return None
    mstar = min(spines[len(spines) // 2:])
    return ('pdiv', a[mstar:]) if mstar < len(a) else ('pdiv', [])

class Ctx:
    def __init__(self, ystr, lsym, K):
        self.y = C.sym_parse(ystr); self.l = lsym; self.q = len(lsym); self.L = 2 * self.q + 4; self.K = K
        self.memo = {}
        self.a = sym_app(self.y, sym_app('S', 'S', self.y), 'Z')
        self.yza = sym_app(self.y, 'Z', self.a)
    def slots(self, W):
        return [C.rename(s, {'v0': 'Z', 'v1': W}) for s in self.l]
    def typ(self, t, d):
        key = (t, d)
        if key in self.memo:
            return self.memo[key]
        self.memo[key] = frozenset(['?'])  # cycle guard
        k = kind(t)
        if k is None and ORACLE:
            pk = pkind(t) if ORACLE2 else None
            if pk is None:
                r = frozenset([("D", ("WILD",))]) if d > 0 else frozenset(["D"])
            elif pk[0] == 'hnf':
                r = frozenset(['?'])
            else:
                r = frozenset(['D']) if d == 0 else frozenset([('D', self.stream('WILD', pk[1], d - 1))])
        elif k is None:
            r = frozenset(["?"])
        elif k[0] == 'hnf':
            if d == 0:
                r = frozenset([('h', k[1])])
            else:
                sets = [self.typ(x, d - 1) for x in k[2]]
                prods = list(itertools.islice(itertools.product(*sets), 64))
                r = frozenset(('h', k[1], p) for p in prods) if len(prods) < 64 else frozenset(['?'])
        else:
            r = frozenset(['D']) if d == 0 else frozenset([('D', self.stream(k[1], k[2], d - 1))])
        self.memo[key] = r
        return r
    def items_of(self, atom):
        """alternatives for the top-down item list produced by one unfolding of atom (and the atom continuing)"""
        if atom == 'Z':
            return [list(reversed(self.slots('Wp')))]
        if atom == 'W0':
            return [[self.yza, self.a]]
        return [list(reversed(self.slots('W0'))), list(reversed(self.slots('Wp')))]
    def stream(self, head, args, d):
        """per-position frozensets of depth-d types of the top-down stream of head args (head an atom)"""
        pos = [self.typ(x, d) for x in reversed(args)]
        # then the stream of the head atom: its first block (alternatives), then the engine Z's blocks
        if head == 'WILD':
            pos = pos + [frozenset(['?'])] * self.L
        if len(pos) < self.L:
            alts = self.items_of(head)
            m = max(len(x) for x in alts)
            for i in range(m):
                s = frozenset()
                for alt in alts:
                    s |= self.typ(alt[i], d) if i < len(alt) else frozenset(['?'])
                pos.append(s)
            blk = [self.typ(x, d) for x in reversed(self.slots('Wp'))]
            while len(pos) < self.L:
                pos.extend(blk)
        return tuple(pos[:self.L])

def compat(t, u):
    if t == '?' or u == '?':
        return True
    if t == 'D' or u == 'D':
        return t == u or (isinstance(t, tuple) and t[0] == 'D' and u == 'D') or (isinstance(u, tuple) and u[0] == 'D' and t == 'D')
    if t[0] != u[0]:
        return False
    if t[0] == 'h':
        return t[1] == u[1] and (len(t) == 2 or len(u) == 2 or all(compat_set({a}, {b}) for a, b in zip(t[2], u[2])))
    if t[1] == ("WILD",) or u[1] == ("WILD",):
        return True
    return all(compat_set(a, b) for a, b in zip(t[1], u[1]))

def compat_set(A, B):
    return any(compat(a, b) for a in A for b in B)

def separate(ystr, lsym, K):
    """first separating position of W(0) vs W(1) streams at depth K, or None"""
    cx = Ctx(ystr, lsym, K)
    left = cx.stream('W0', [], K)
    right = cx.stream('Z', list(reversed(list(reversed(cx.slots('W0'))))), K)  # Z' l(Z', W0') -> top-down = reversed slots
    for i, (A, B) in enumerate(zip(left, right)):
        if not compat_set(A, B):
            return i
    return None

def tags(c):
    if not isinstance(c, tuple):
        return []
    out = [c[0]]
    for x in c[1:]:
        if isinstance(x, tuple):
            out += tags(x)
        elif isinstance(x, list):
            for y in x:
                out += tags(y)
    return out

def word0(ystr, lsym):
    cx = Ctx(ystr, lsym, 0)
    show = lambda s: '/'.join(sorted(x if isinstance(x, str) else f'h{x[1]}' for x in s))
    return [show(cx.typ(s, 0)) for s in cx.slots('Wp')], show(cx.typ(cx.a, 0))

if __name__ == '__main__':
    inp, out, K = sys.argv[1], sys.argv[2], int(sys.argv[3])
    rows = [json.loads(l) for l in open(inp)]
    with open(out, 'a') as f:
        for r in rows:
            t0 = time.time()
            ry, lsym = C.sym_round(r['y'])
            res = {'y': r['y'], 'src': r.get('src'), 'q': len(lsym)}
            res['word'], res['ta'] = word0(r['y'], lsym)
            for k in range(K + 1):
                try:
                    res[f'sep{k}'] = separate(r['y'], lsym, k)
                except RecursionError:
                    res[f'sep{k}'] = 'rec'
            if r.get("src") == "rand":
                import stage435_wbase as D
                c = D.certify1(r["y"])
                res["route"] = c["route"]
                cert = c["cert"][1] if c["route"] == "shift" else c["cert"]
                res["cdepth"] = C.cert_depth(cert) if cert else None
                res["ctags"] = sorted(set(tags(cert))) if cert else None
                res["cert"] = str(cert)[:120]
            res["sec"] = round(time.time() - t0, 2); res['peakMB'] = round(peak_mb())
            f.write(json.dumps(res) + '\n'); f.flush()
