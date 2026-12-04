# Soundness attack on typeSep (d4_inv). python3 e5_attack.py MODE SEED NY
import sys, json, random, time, collections
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_inv import *
from e5_exact import Exact, match, member, concrete, Fa, Wa, has_unknown
mode, seed, NY = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(seed)
ALLY = [json.loads(l) for l in open('e5_ys.jsonl')]
def sample_ys(k):
    # stratified: all 15 open + random, q mix
    opens = [r for r in ALLY if r['c437'] == 'open']
    rest = rnd.sample(ALLY, k)
    return (opens + rest)[:max(k, 15)]
cnt = collections.Counter(); fails = []
T0 = time.time()
def sepl(A, B):
    for i, (x, z) in enumerate(zip(A, B)):
        if not compat_set(x, z): return i
    return None

def redexes(t, path=()):
    """paths to redexes S x y z"""
    out = []
    if isinstance(t, tuple):
        h, a = C.sym_spine(t)
        if h == 'S' and len(a) >= 3:
            # the redex S a0 a1 a2 sits at the subterm with exactly 3 args: path = 'f' * (len(a) - 3)
            out.append(path + ('f',) * (len(a) - 3))
        out += redexes(t[1], path + ('f',))
        out += redexes(t[2], path + ('x',))
    return out
def contract_at(t, path):
    if not path:
        h, a = C.sym_spine(t); assert h == 'S' and len(a) == 3
        return C.sym_head_step(t)
    if path[0] == 'f': return ('app', contract_at(t[1], path[1:]), t[2])
    return ('app', t[1], contract_at(t[2], path[1:]))
def rand_reduct(t, k, cap=3000):
    for _ in range(k):
        rs = list(set(redexes(t)))
        if not rs: break
        u = contract_at(t, rnd.choice(rs))
        if size(u) > cap: break
        t = u
    return t
def rand_term(n, atoms):
    if n == 1: return rnd.choice(atoms)
    k = rnd.randint(1, n - 1)
    return ('app', rand_term(k, atoms), rand_term(n - k, atoms))

if mode == 'concrete':
    # M0: Exact.unfold against real head reduction of concrete S-terms
    for r in sample_ys(NY):
        ry, lsym = C.sym_round(r['y']); ex = Exact(r['y'], lsym); y = ex.y
        for (j, b) in ((0, 1), (1, 1), (2, 1), (0, 2), (3, 2)):
            for head in (Fa(j, b), Wa(0, j, b), Wa(1, j, b), Wa(2, j, b)):
                L = ex.L
                pred = [concrete(x, y) for x in ex.stream_items(head, [], L)]
                t = concrete(head, y); ok = None
                for st in range(3000):
                    h, a = C.sym_spine(t)
                    if len(a) >= L + 40:
                        got = list(reversed(a))[:L]
                        ok = got == pred; break
                    t = C.sym_head_step(t)
                    if t is None or size(t) > 200000: break
                cnt['checked' if ok is not None else 'cap'] += 1
                if ok is False:
                    cnt['MISMATCH'] += 1; fails.append((r['y'], head))
elif mode == 'typing':
    # M1: exact types (concrete parameters) lie in the symbolic sets, position by position
    for r in sample_ys(NY):
        ry, lsym = C.sym_round(r['y']); ex = Exact(r['y'], lsym)
        for d in range(4):
            cx = Ctx(r['y'], lsym, d)
            symL = cx.stream('W0', [], d); symR = cx.stream('Z', cx.slots('W0'), d)
            symZ = cx.stream('Z', [], d); symWp = cx.stream('Wp', [], d)
            for (j, b) in ((0, 1), (1, 1), (2, 1), (0, 2), (2, 2), (5, 3), (0, 4)):
                Z = Fa(j, b)
                for S_, items in ((symL, ex.stream_items(Wa(0, j, b), [], ex.L)),
                                  (symR, ex.stream_items(Wa(1, j, b), [], ex.L)),
                                  (symZ, ex.stream_items(Z, [], ex.L)),
                                  (symWp, ex.stream_items(Wa(rnd.randint(1, 4), j, b), [], ex.L))):
                    for i, (Sset, it) in enumerate(zip(S_, items)):
                        e = ex.typ(it, d)
                        cnt['positions'] += 1
                        if not member(e, Sset):
                            cnt['FAIL'] += 1; fails.append((r['y'], d, j, b, i, str(e)[:200], str(Sset)[:200]))
                        if has_unknown(e): cnt['exact_has_?'] += 1
elif mode == 'pairs':
    # M2: symbolic joinable pairs (valid for every / some admissible valuation) must never separate
    for r in sample_ys(NY):
        ry, lsym = C.sym_round(r['y'])
        cx = Ctx(r['y'], lsym, 3)
        base = list(cx.slots('W0')) + list(cx.slots('Wp')) + [cx.a, cx.yza]
        base += [rand_term(rnd.randint(3, 9), ['S', 'S', 'S', 'Z', 'W0', 'Wp']) for _ in range(6)]
        base += [C.sym_app(rnd.choice(['Z', 'W0', 'Wp']), *rnd.sample(base[:cx.q * 2 + 2], 2)) for _ in range(4)]
        def unf(t):
            """replace the head atom by one valid unfolding (some valuation)"""
            h, a = C.sym_spine(t)
            if h == 'Z': items = cx.slots('Wp')
            elif h == 'W0': items = [cx.a, cx.yza]
            elif h == 'Wp': items = cx.slots(rnd.choice(['W0', 'Wp']))
            else: return None
            return C.sym_app('Z', *items, *a)
        pairs = []
        for t in base:
            pairs.append(('reduct1', t, rand_reduct(t, 1)))
            pairs.append(('reductk', t, rand_reduct(t, rnd.randint(2, 8))))
            pairs.append(('two', rand_reduct(t, rnd.randint(1, 5)), rand_reduct(t, rnd.randint(1, 5))))
            h, _ = C.sym_spine(t)
        for h in ('Z', 'W0', 'Wp'):
            for k in range(1, 4):
                extra = [rand_reduct(rnd.choice(base), 0) for _ in range(rnd.randint(0, 3))]
                t0 = C.sym_app(h, *extra); t = t0
                for _ in range(k):
                    t = unf(t)
                pairs.append((f'unfold{h}{k}', t0, t))
                # with a reduct inside one side's items
                pairs.append((f'unfold{h}{k}+red', t0, rand_reduct(t, rnd.randint(1, 4))))
        # head reducts of slot items (symbolic head steps, any count)
        for t in base:
            u = t
            for k in range(rnd.randint(1, 30)):
                v = C.sym_head_step(u)
                if v is None or size(v) > 3000: break
                u = v
            pairs.append(('headred', t, u))
        for tag, t, u in pairs:
            for d in range(4):
                A, B = cx.typ(t, d), cx.typ(u, d)
                cnt['pairs'] += 1; cnt[tag[:6]] += 1
                if not compat_set(A, B):
                    cnt['FAIL'] += 1; fails.append((r['y'], tag, d, show(t)[:300], show(u)[:300]))
                if A == frozenset(['?']) or B == frozenset(['?']): cnt['trivial?'] += 1
        # stream-level: W0 vs Z a yZa ; W1 vs Z l(Z,W0); Wp vs Z l(Z,W0|Wp)
        for d in range(4):
            for tag, A, B in (('W0=unf', cx.stream('W0', [], d), cx.stream('Z', [cx.a, cx.yza], d)),
                              ('Wp~unf0', cx.stream('Wp', [], d), cx.stream('Z', cx.slots('W0'), d)),
                              ('Wp~unfp', cx.stream('Wp', [], d), cx.stream('Z', cx.slots('Wp'), d)),
                              ('Z~unf', cx.stream('Z', [], d), cx.stream('Z', cx.slots('Wp'), d)),
                              ('Z~unf2', cx.stream('Z', [], d), cx.stream('Z', cx.slots('Wp') + cx.slots('Wp'), d))):
                cnt['pairs'] += 1; cnt['stream'] += 1
                if sepl(A, B) is not None:
                    cnt['FAIL'] += 1; fails.append((r['y'], tag, d, sepl(A, B)))
elif mode == 'convy':
    # M3: convertible y (one-step reducts y' of y with the round property; same-NF pairs) never separate
    ys = sample_ys(NY)
    def streams(ystr, d):
        ry, l = C.sym_round(ystr); cx = Ctx(ystr, l, d)
        return cx.stream('W0', [], d), cx.stream('Z', cx.slots('W0'), d), len(l)
    for r in ys:
        y = C.sym_parse(r['y'])
        cands = set()
        for _ in range(6):
            yp = rand_reduct(y, rnd.randint(1, 3), cap=60)
            if yp != y: cands.add(show(yp))
        # also an expansion: y ~ S K-free context? use y' = reduct of (S S S ...)? skip
        for yp in cands:
            q, l = round_ok(yp)
            if not q: cnt['reduct_no_round'] += 1; continue
            for d in range(4):
                a0, a1, qa = streams(r['y'], d); b0, b1, qb = streams(yp, d)
                cnt['pairs'] += 2
                if qa != qb: cnt['q_differs'] += 1
                for tag, A, B in (('W0', a0, b0), ('W1', a1, b1)):
                    if sepl(A, B) is not None:
                        cnt['FAIL'] += 1; fails.append((r['y'], yp, tag, d, sepl(A, B)))
                # control: the target pair across y and y' must still separate whenever it separates for y
                if sepl(a0, a1) is not None:
                    cnt['target_sep_y'] += 1
                    cnt['target_sep_yp'] += sepl(b0, b1) is not None
print(json.dumps({'mode': mode, 'seed': seed, 'NY': NY, 'counts': dict(cnt), 'fails': fails[:30],
                  'sec': round(time.time() - T0, 1), 'peakMB': round(peak_mb())}))
