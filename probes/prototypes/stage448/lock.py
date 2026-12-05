# n16 (2): lockstep two-counter engine search.
# For every pure-S term with n leaves: run the head reduction (S-spine form) for <= H steps; if an hnf is reached,
# recurse into its components (depth <= 2). Each state is abstracted: maximal right towers f^k b (k >= 2) and maximal
# runs of identical spine arguments become height parameters. A skeleton that recurs >= 3 times with heights in
# arithmetic progression (constant nonzero difference d) is a "recurrence"; nnz(d) >= 2 is a LOCKSTEP candidate.
import sys, json, time, os
KPS = tuple(int(x) for x in os.environ.get('KPS', '0,3,4,5,6').split(','))

def gen(n, memo={}):
    if n in memo: return memo[n]
    if n == 1: r = ['S']
    else:
        r = []
        for k in range(1, n):
            for a in gen(k):
                for b in gen(n - k):
                    r.append((a, b))
    memo[n] = r
    return r

class Ctx:
    def __init__(self):
        self.tab = {}; self.kids = [None]; self.sz = [1]
        self.sk = {}; self.skmemo = {}
    def mk(self, f, a):
        k = (f, a)
        r = self.tab.get(k)
        if r is None:
            r = len(self.kids); self.tab[k] = r; self.kids.append(k); self.sz.append(self.sz[f] + self.sz[a])
        return r
    def intern(self, t):
        if t == 'S': return 0
        return self.mk(self.intern(t[0]), self.intern(t[1]))
    def spine(self, n):
        args = []
        while n != 0:
            f, a = self.kids[n]; args.append(a); n = f
        return args[::-1]
    def skid(self, key):
        r = self.sk.get(key)
        if r is None: r = self.sk[key] = len(self.sk)
        return r
    def skel(self, n):
        r = self.skmemo.get(n)
        if r is not None: return r
        if n == 0:
            r = (self.skid('S'), ())
        else:
            f, a = self.kids[n]
            k = 1; cur = a
            while cur != 0 and self.kids[cur][0] == f:
                k += 1; cur = self.kids[cur][1]
            if k >= 2:
                sf, hf = self.skel(f); sb, hb = self.skel(cur)
                r = (self.skid(('T', sf, sb)), (k,) + hf + hb)
            else:
                sf, hf = self.skel(f); sa, ha = self.skel(a)
                r = (self.skid(('A', sf, sa)), hf + ha)
        self.skmemo[n] = r
        return r
    def state_skel(self, args):
        keys = []; hs = []
        i = 0
        while i < len(args):
            j = i
            while j + 1 < len(args) and args[j + 1] == args[i]: j += 1
            s, h = self.skel(args[i])
            if j - i + 1 >= 2:
                keys.append(('R', s)); hs.append(j - i + 1)
            else:
                keys.append(s)
            hs.extend(h)
            i = j + 1
        return tuple(keys), tuple(hs)

def run(ctx, n, H, cap, depth, path, out):
    args = ctx.spine(n)
    seen = {}
    steps = 0
    while len(args) >= 3 and steps < H:
        if sum(ctx.sz[a] for a in args) > cap:
            break
        for kp in KPS:
          if kp and len(args) < kp: continue
          key, hs = ctx.state_skel(args[:kp] if kp else args)
          lst = seen.setdefault((kp, key), [])
          lst.append((steps, hs))
          if len(lst) >= 4:
            (s0, h0), (s1, h1), (s2, h2), (s3, h3) = lst[-4:]
            if len(h0) == len(h1) == len(h2) == len(h3):
                d0 = tuple(b - a for a, b in zip(h0, h1))
                d1 = tuple(b - a for a, b in zip(h1, h2)); d2 = tuple(b - a for a, b in zip(h2, h3))
                if d0 == d1 == d2 and any(d1):
                    nz = [i for i, x in enumerate(d1) if x]
                    # independent: two moving counters whose heights differ at some occurrence (not mere copies)
                    indep = any(h0[i] != h0[j] or h3[i] != h3[j] for i in nz for j in nz if i < j)
                    nnz = 2 if indep else 1
                    out.append({'path': path, 'kp': kp, 'step': s3, 'period': s3 - s2, 'd': d1, 'h': h3, 'nnz': nnz,
                                'nargs': len(args)})
                    if (nnz >= 2 and kp == 0) or len(out) > 200:
                        return 'rec'
        x, y, z = args[0], args[1], args[2]
        args = ctx.spine(x) + [z, ctx.mk(y, z)] + args[3:]
        steps += 1
    if len(args) < 3:
        if depth > 0:
            for i, a in enumerate(args):
                run(ctx, a, H, cap, depth - 1, path + str(i), out)
        return 'hnf'
    return 'cap' if steps < H else 'H'

def main():
    nlo, nhi, H, cap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    part, nparts = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
    t0 = time.time()
    for nl in range(nlo, nhi + 1):
        stats = {}
        for idx, t in enumerate(gen(nl)):
            if idx % nparts != part: continue
            ctx = Ctx(); out = []
            st = run(ctx, ctx.intern(t), H, cap, 2, '', out)
            stats[st] = stats.get(st, 0) + 1
            lock = [o for o in out if o['nnz'] >= 2]
            for kp in (0, 3, 4, 5, 6):
                if any(o['kp'] == kp for o in out): stats['rec%d' % kp] = stats.get('rec%d' % kp, 0) + 1
                if any(o['kp'] == kp and o['nnz'] >= 2 for o in out): stats['lock%d' % kp] = stats.get('lock%d' % kp, 0) + 1
            if lock:
                stats['lock'] = stats.get('lock', 0) + 1
                print(json.dumps({'leaves': nl, 'idx': idx, 'term': repr(t), 'lock': sorted(lock, key=lambda o: o['kp'])[:4], 'rec0': [o for o in out if o['kp']==0][:2]}), flush=True)
            elif any(o['kp'] == 0 for o in out):
                print(json.dumps({'leaves': nl, 'idx': idx, 'term': repr(t), 'rec0': [o for o in out if o['kp']==0][:3]}), flush=True)
        print('#', nl, stats, round(time.time() - t0, 1), file=sys.stderr, flush=True)

if __name__ == '__main__':
    main()
