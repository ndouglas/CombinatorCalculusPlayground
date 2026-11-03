# Stage 407b: THE RELATION SPECTRUM CENSUS. Which relations R(a, d) does {S,C} decide by normalization?
# A family is a tree over S, C and holes A, D (each filled by the σ₁ numeral N_a resp. N_d, a hole may be
# repeated); its HALTING SET is {(a, d) : the instance has a normal form}. Fates per point: H (normal form,
# leftmost-outermost with fuel), N (certified: subterm / head-prefix recurrence, see stage407_lib), U (unknown).
# SOURCES
#   gen    every tree with ≤ MAXN leaves (holes count as leaves), 1–3 A's, 1–3 D's, closed subtrees normal,
#          head active (top_active), canonical under the swap A ↔ D (the transposed family is not re-run).
#   spine  h X₁ … X_k, h a leaf (S, C, A, D), 2 ≤ k ≤ 6 arguments, each X_i ∈ {A, D} or a closed normal form
#          ≤ 5 leaves; fixed material (S/C leaves, incl. h) ≤ MAXF; 1–3 A's, 1–3 D's; ≥ 8 leaves in total
#          (smaller spines are already in gen ≤ 7); swap-canonical.
#   tmpl   designed templates around the Stage 405 tester: spines built from a pattern of holes and two or
#          three closed items X, Y (, Z) ≤ MAXF leaves each (patterns listed in TEMPLATES).
# PIPELINE (streamed, nothing stored but survivors):
#   screen1  (a, d) ∈ [0,5]², fuel 400: drop if the H/non-H pattern is constant (H everywhere / nowhere).
#   screen2  [0,10]², fuel 1500: drop if the halting set is a function of a alone or of d alone, empty or full.
#   full     [0,G]², fuel 10000, cap 100000; if at most 60 points are U, each is re-run at 10× (fresh heap). Classified by stage407_lib.classify on the
#            region a, d ≥ 2 (rows/columns 0, 1 are boundary) — labels: empty, full, finite, fn(φ) (the halting
#            set is a function of φ = u a − v d, e.g. fn(a-d) with keys [0] is the line a = d, fn(1a-2d) keys
#            [c] is the line a = 2d + c), periodic(m), irregular.  U never counts as divergence; every record
#            carries its U count.
# OUTPUT: class counts, and for each class the distinct fate grids (behaviours) with their smallest witness;
# all survivors of the full stage are written to probes/stage407_census_<source><MAXN>.jsonl for later stages.
# Usage: python3 probes/stage407_census.py gen 7 24 | spine 6 24 | tmpl 5 24
import sys, os, time, json, itertools
from poolguard import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import *

SRC = sys.argv[1]; MAXN = int(sys.argv[2]); G = int(sys.argv[3]) if len(sys.argv) > 3 else 24
WORKERS = int(os.environ.get('WORKERS', '10'))
TEMPLATES = [
    # hole patterns with X, Y, Z closed items (strings are spine items)
    ['D', 'A', 'D', 'X', 'Y'], ['A', 'D', 'A', 'X', 'Y'],
    ['D', 'A', 'D', 'X', 'D', 'Y'], ['D', 'A', 'D', 'X', 'Y', 'D'], ['D', 'A', 'D', 'D', 'X', 'Y'],
    ['D', 'D', 'A', 'D', 'X', 'Y'], ['D', 'A', 'D', 'A', 'X', 'Y'], ['D', 'A', 'A', 'X', 'Y'],
    ['D', 'D', 'A', 'X', 'Y'], ['A', 'D', 'D', 'X', 'Y'], ['D', 'A', 'X', 'D', 'Y'],
    ['X', 'D', 'A', 'D', 'Y'], ['X', 'A', 'D', 'D', 'Y'], ['X', 'D', 'D', 'A', 'Y'], ['X', 'D', 'A', 'Y', 'D'],
    ['D', 'A', 'D', ('X', 'D'), 'Y'], ['D', 'A', 'D', 'X', ('Y', 'D')], ['D', 'A', 'D', ('X', 'A'), 'Y'],
    ['D', 'A', ('D', 'X'), 'Y'], ['D', ('A', 'X'), 'D', 'Y'],
]

def canon(t):
    s = swapAD(t)
    return repr(t) <= repr(s)

def src_gen():
    for n in range(2, MAXN + 1):
        for t in gen_trees(n, ('A', 'D')):
            if not (1 <= count(t, 'A') <= 3 and 1 <= count(t, 'D') <= 3): continue
            if not top_active(t) or not canon(t): continue
            yield t

def src_spine():
    NF = {n: closed_normal(n) for n in range(1, 6)}
    for k in range(2, 7):
        for h in ('S', 'C', 'A', 'D'):
            hf = 1 if h in 'SC' else 0
            for kinds in itertools.product('ADF', repeat=k):
                items = [h] + list(kinds)
                na = items.count('A'); nd = items.count('D'); nf = kinds.count('F')
                if not (1 <= na <= 3 and 1 <= nd <= 3): continue
                if h in 'SC' and k < 3: continue
                for sizes in itertools.product(range(1, 6), repeat=nf):
                    if hf + sum(sizes) > MAXN or hf + sum(sizes) + na + nd < 8: continue
                    for fills in itertools.product(*[NF[s] for s in sizes]):
                        it = iter(fills); full = [x if x != 'F' else next(it) for x in items]
                        t = from_spine(full)
                        if not top_active(t) or not canon(t): continue
                        yield t

def src_tmpl():
    NF = [x for n in range(1, MAXN + 1) for x in closed_normal(n)]
    def subst(p, env):
        if isinstance(p, tuple): return (subst(p[0], env), subst(p[1], env))
        return env.get(p, p)
    for pat in TEMPLATES:
        vars_ = sorted({v for v in repr(pat) if v in 'XYZ'})
        for fills in itertools.product(NF, repeat=len(vars_)):
            env = dict(zip(vars_, fills))
            t = from_spine([subst(p, env) for p in pat])
            if top_active(t): yield t

def shape_key(rows): return ''.join(r.replace('U', '-').replace('N', '-') for r in rows)

HP = None
def work(t):
    global HP
    if HP is None or len(HP[0].L) > 150000: HP = [Heap()]
    r1 = grid(HP, t, 5, 400, 4000)
    hs = sum(r.count('H') for r in r1)
    if hs == 0 or hs == 36: return None
    r2 = grid(HP, t, 10, 1500, 10000)
    c2 = classify(r2)
    if c2[0] in ('empty', 'full') or c2[0] in ('fn(a-only)', 'fn(d-only)'): return None
    rows = grid(HP, t, G, 10000, 100000)
    if 0 < sum(r.count('U') for r in rows) <= RERUN_MAX:
        rows = [''.join(f if f != 'U' else _rerun(t, a, d) for a, f in enumerate(r)) for d, r in enumerate(rows)]
    return (t, rows, classify(rows))
RERUN_MAX = 60
def _rerun(t, a, d):
    hp = Heap()
    return normalize(hp, build(hp, t, {'A': a, 'D': d}), 100000, 1000000)[0]

def main():
    t0 = time.time()
    src = {'gen': src_gen, 'spine': src_spine, 'tmpl': src_tmpl}[SRC]
    print(f"== Stage 407b relation census: source {SRC} {MAXN}, full grid [0,{G}]²", flush=True)
    n = 0; surv = 0; classes = {}; behav = {}
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'stage407_census_{SRC}{MAXN}.jsonl')
    with open(outp, 'w') as fo, Pool(WORKERS) as pool:
        for res in pool.imap_unordered(work, src(), chunksize=64):
            n += 1
            if n % 100000 == 0: print(f"   … {n} families, {surv} survivors, {time.time()-t0:.0f}s", flush=True)
            if res is None: continue
            t, rows, c = res; surv += 1
            lab = c[0]; classes[lab] = classes.get(lab, 0) + 1
            key = shape_key(rows)
            e = behav.get(key)
            if e is None or (leaves(t), render(t)) < (leaves(e[0]), render(e[0])):
                behav[key] = [t, rows, c, (e[3] + 1) if e else 1]
            else: e[3] += 1
            fo.write(json.dumps({'t': render(t), 'tree': t, 'rows': rows, 'cls': c}) + '\n')
    print(f"families {n}; survivors of both screens {surv}; time {time.time()-t0:.0f}s")
    print("-- classes of survivors (label: count):")
    for k in sorted(classes): print(f"   {k:14s} {classes[k]}")
    print(f"-- distinct halting sets: {len(behav)}; per class, each with its smallest witness and #families:")
    byc = {}
    for key, (t, rows, c, cnt) in behav.items(): byc.setdefault(str(c[0]) + ' ' + (str(c[1]) if c[0].startswith('fn') else ''), []).append((t, rows, c, cnt))
    for k in sorted(byc):
        L = sorted(byc[k], key=lambda x: (leaves(x[0]), render(x[0])))
        print(f"\n [{k}] {len(L)} distinct sets, {sum(x[3] for x in L)} families")
        for (t, rows, c, cnt) in L[:6]:
            nU = sum(r.count('U') for r in rows)
            print(f"   {render(t)}   ({leaves(t)} leaves; {cnt} families; U {nU}; cls {c})")
    print(f"\ntotal time {time.time()-t0:.0f}s")

if __name__ == '__main__':
    main()
