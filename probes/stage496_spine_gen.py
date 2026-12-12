# Stage 496: generator of the spinedata block of Universality/SpineBottomData.lean.
#
# The Python twin of SpineBottom.lean's exposure checker (`gk`, `fill`, BEKW `st`, `headOk`, `anchored`, `cands`,
# `tok`, `expo`), token for token on filled (hole-free) terms (a `Y` leaf is
# treated as non-S; the twin is only ever applied to fillings), so that the round recorded for each row is the round the kernel checks.
#
# Rows (class, round, context):
#   * the 97 deep-equal pairs, in CertAut.lean's order `deq_f47 ++ deq_fr50` (contexts and classes from
#     stage492_certaut_gen.deq_pairs, tracked);
#   * a stratified census sample: `probes/stage496_census_sample.json` (tracked), selected by `--select` from the
#     untracked R49 scan `probes/prototypes/stage495/lefford_out/fz3.jsonl` (sha256 FZ3_SHA256 below): for each class
#     P1-P4 and each stratum (`nf`: R0 normal form; `budget`: no R0 normal form within the R46 budget), rows ordered by
#     sha256 of the context, bucketed by exposure round, taken round-robin over the rounds, PER_STRATUM rows whose
#     fillings at the exposure round have <= MAX_FILL leaves. fz3.jsonl is R49's 32,567-row residue (the rows its
#     third scanner pass saw), not the 220,951-row population, and the selection is conditioned on exposure.
# For each row the generator records the least round r <= MAX_ROUND at which `expo` (depth FUEL) succeeds on the two
# fillings of the r-th Gross-Knuth round; the Lean side re-checks exactly `exposeAt τ₁ τ₂ FUEL r C`.
#
# Usage: --emit (print the block), --write (splice it into the Lean file), --check (compare with disk),
#        --select (re-select the census sample from fz3.jsonl and write the tracked JSON), --stats.
# Deterministic; single process; --select < 1 GB, < 60 s (scans fz3.jsonl); --emit / --check < 1 GB, < 30 s.
import hashlib
import json
import os
import re
import sys

import stage492_certaut_gen as G92

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality', 'SpineBottomData.lean')
HNF = os.path.join(ROOT, 'CombinatorCalculusPlayground', 'Universality', 'HnfAut.lean')
SAMPLE = os.path.join(HERE, 'stage496_census_sample.json')
FZ3_REL = os.path.join('probes', 'prototypes', 'stage495', 'lefford_out', 'fz3.jsonl')
FZ3_SHA256 = '5204304a4360a3b5aaadd2e75ab03a8b78f9cd0438438b2b1a32dcd8db5d1e43'
FUEL = 24
MAX_ROUND = 12
MAX_FILL = 3000
PER_STRATUM = 25
CLASSES = ('P1', 'P2', 'P3', 'P4')
STRATA = ('nf', 'budget')

S, Y = 'S', 'Y'
parse, show, lean_ctx = G92.parse, G92.show, G92.lean_ctx


def bekw_table():
    """HnfAut.lean's `tab` (re-parsed from the Lean source)"""
    txt = open(HNF).read()
    blk = txt.split('def tab : List (List Nat) := [')[1].split('-- END tab')[0]
    tab = [list(map(int, r.split(','))) for r in re.findall(r'\[([0-9, ]+)\]', blk)]
    assert len(tab) == 35 and all(len(r) == 35 for r in tab)
    return tab


TAB = bekw_table()
TWINS = {k: (parse(a), parse(b)) for k, (a, b) in G92.TWINS.items()}
_ST = {}


def st(t):
    if t == S:
        return 0
    r = _ST.get(t)
    if r is None:
        r = _ST[t] = TAB[st(t[0])][st(t[1])] % 35
    return r


def gk(c):
    """Certify.gk: one Gross-Knuth round (complete development of the S redexes; holes inert)"""
    if isinstance(c, tuple):
        f, x = c
        if isinstance(f, tuple) and isinstance(f[0], tuple) and f[0][0] == S:
            ga, gb, gc = gk(f[0][1]), gk(f[1]), gk(x)
            return ((ga, gc), (gb, gc))
        return (gk(f), gk(x))
    return c


def fill(c, t):
    if c == Y:
        return t
    if c == S:
        return S
    return (fill(c[0], t), fill(c[1], t))


def size(t):
    return 1 if not isinstance(t, tuple) else size(t[0]) + size(t[1])


def rh(t):
    n = 0
    while isinstance(t, tuple):
        t, n = t[1], n + 1
    return n


def node_at(j, t):
    while True:
        if rh(t) == j:
            return t
        if not isinstance(t, tuple):
            return None
        t = t[1]


def head_ok(f):
    if f == S:
        return True
    if isinstance(f, tuple) and f[0] == S:
        return True
    return isinstance(f, tuple) and st(f) == 34


def anchored(t):
    while isinstance(t, tuple):
        if not head_ok(t[0]):
            return False
        t = t[1]
    return t == S


def tok(k, t):
    if k[0] == 'node':
        n = node_at(k[1], t)
        return n if n is not None and anchored(n) else None
    if not isinstance(t, tuple):
        return None
    f, c = t
    if k[0] == 's1':
        return f[1] if isinstance(f, tuple) and f[0] == S else None
    if k[0] == 's2':
        return c if isinstance(f, tuple) and f[0] == S else None
    if k[0] == 'sc':
        return c if f == S else None
    if k[0] == 'nf':
        return f if st(f) == 34 else None
    if k[0] == 'na':
        return c if st(f) == 34 else None
    raise ValueError(k)


def cands(node_ok, u1, u2):
    out = [('s1',), ('nf',)]
    if not (anchored(u1) and anchored(u2)):
        out += [('s2',), ('sc',), ('na',)]
    if node_ok:
        out += [('node', j) for j in range(rh(u1))]
    return out


def expo(t1, t2, n, node_ok, u1, u2):
    """SpineBottom.expo; returns the address found (a token list) or None"""
    if u1 == t1 and u2 == t2:
        return []
    if n == 0:
        return None
    for k in cands(node_ok, u1, u2):
        a, b = tok(k, u1), tok(k, u2)
        if a is not None and b is not None:
            r = expo(t1, t2, n - 1, k[0] != 'node', a, b)
            if r is not None:
                return [k] + r
    return None


def expose_round(cls, ctx, max_round=MAX_ROUND, cap=300000):
    """least r <= max_round with exposeAt (FUEL) true, with the address and the filled size; None if not found"""
    t1, t2 = TWINS[cls]
    c = ctx
    for r in range(max_round + 1):
        if size(c) > cap:
            return None
        u1, u2 = fill(c, t1), fill(c, t2)
        a = expo(t1, t2, FUEL, True, u1, u2)
        if a is not None:
            return r, a, max(size(u1), size(u2))
        c = gk(c)
    return None


def deq_rows():
    """(class, round, context) for CertAut's deq_f47 ++ deq_fr50, in order"""
    out = []
    for _src, cls, c in G92.deq_pairs():
        res = expose_round(cls, c)
        assert res is not None, show(c)
        out.append((cls, res[0], c))
    return out


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def fz3_path():
    import subprocess
    cands_ = [os.path.join(ROOT, FZ3_REL)]
    try:
        common = subprocess.run(['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'], cwd=HERE,
                                capture_output=True, text=True, check=True).stdout.strip()
        cands_.append(os.path.join(os.path.dirname(common), FZ3_REL))
    except (OSError, subprocess.CalledProcessError):
        pass
    for p in cands_:
        if os.path.exists(p):
            return p
    return None


def select(path):
    data = open(path, 'rb').read()
    assert hashlib.sha256(data).hexdigest() == FZ3_SHA256, 'fz3.jsonl digest mismatch'
    rows = [json.loads(l) for l in data.decode().splitlines() if l.strip()]
    out = []
    for cls in CLASSES:
        for s in STRATA:
            pool = sorted({r['ctx'] for r in rows if r['pair'] == cls and r['s'] == s}, key=sha)
            buckets = {}
            for ctx in pool:
                res = expose_round(cls, parse(ctx))
                if res is not None and res[2] <= MAX_FILL:
                    buckets.setdefault(res[0], []).append(ctx)
            picked, rounds = [], sorted(buckets)
            i = 0
            while len(picked) < PER_STRATUM and any(len(buckets[r]) > i for r in rounds):
                for r in rounds:
                    if len(buckets[r]) > i and len(picked) < PER_STRATUM:
                        picked.append(buckets[r][i])
                i += 1
            out += [{'pair': cls, 's': s, 'ctx': c} for c in picked]
    return out


def sample_rows():
    out = []
    for r in json.load(open(SAMPLE)):
        c = parse(r['ctx'])
        res = expose_round(r['pair'], c)
        assert res is not None, r
        out.append((r['pair'], res[0], c, r['s']))
    return out


BEGIN = '-- BEGIN spinedata (generated by probes/stage496_spine_gen.py --write; do not edit by hand)'
END = '-- END spinedata'


def emit():
    deq = deq_rows()
    samp = sample_rows()
    cidx = {c: i + 1 for i, c in enumerate(CLASSES)}
    out = [BEGIN]
    out.append('/-- the exposure rounds of the 97 deep-equal pairs, in the order `deq_f47 ++ deq_fr50` (class 1-4 = P1-P4, '
               'round, context); `expose(FUEL = %d)` succeeds at that Gross-Knuth round. -/' % FUEL)
    out.append('def deq97 : List (Nat × Nat × Ctx) := [')
    out.append(',\n'.join('  (%d, %d, %s)' % (cidx[k], r, lean_ctx(c)) for k, r, c in deq) + ']')
    out.append('')
    out.append('/-- a stratified census sample (`probes/stage496_census_sample.json`; per class P1-P4 and stratum nf / '
               'budget %d rows, round-robin over exposure rounds, among exposed rows): (class, round, context). -/' % PER_STRATUM)
    out.append('def census : List (Nat × Nat × Ctx) := [')
    out.append(',\n'.join('  (%d, %d, %s)' % (cidx[k], r, lean_ctx(c)) for k, r, c, _s in samp) + ']')
    out.append(END)
    return '\n'.join(out)


def block_on_disk(path=OUT):
    text = open(path).read()
    i, j = text.index(BEGIN), text.index(END)
    return text[i:j + len(END)]


def splice(text, block):
    i, j = text.index(BEGIN), text.index(END)
    return text[:i] + block + text[j + len(END):]


def main(argv):
    if '--select' in argv:
        p = fz3_path()
        assert p, 'fz3.jsonl not found'
        rows = select(p)
        with open(SAMPLE, 'w') as f:
            json.dump(rows, f, indent=0, sort_keys=True)
            f.write('\n')
        print('selected', len(rows))
    if '--stats' in argv:
        from collections import Counter
        deq = deq_rows()
        samp = sample_rows()
        print('deq rounds', sorted(Counter(r for _, r, _ in deq).items()))
        print('sample', Counter((k, s) for k, _, _, s in samp))
        print('sample rounds', sorted(Counter(r for _, r, _, _ in samp).items()))
    if '--emit' in argv:
        print(emit())
    if '--write' in argv:
        text = open(OUT).read()
        with open(OUT, 'w') as f:
            f.write(splice(text, emit()))
    if '--check' in argv:
        ok = block_on_disk() == emit()
        print('block identical' if ok else 'block DIFFERS')
        return 0 if ok else 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
