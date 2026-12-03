# Stage 434: symbolic mismatch certificates for the 2-leaf-layer sawtooth (Theorem S' instantiated by computation).
# For each of the 40 distinct trailing arguments y of probes/stage432_classify.out: the symbolic round
#   y v0 v1 ->h^ry v0 l_0 ... l_{q-1}                (lsym, apps order; v0 = Z, v1 = W)
# the two slots (sW: l_sW = v1; sH: l_sH ->h^rH v0 g_0 ... g_{r-1}), and for each d = 1 .. q-1 a slot s and a
# six-rule certificate that slot s of l Z W_0 and slot s+d of l Z' W_0' are not joinable.
# Certificate atoms (the Lean var index): v0 = Z, v1 = Z', v(2+2k) = W_k = saw2W (b-k) y Z, v(3+2k) = W_k' = saw2W (b'-k) y Z'.
# A W-atom v >= 2 has engine atom v % 2 and successor v + 2; unfolding alternatives: [succ] for k = 0, [zero, succ] for k >= 1.
# check_cert is the Python twin of the Lean checkCert (Universality/Certificates.lean): same rule order, alignment by drop,
# alternative order [zero, succ].  term_table() gives every open term's y, start state (j, b), b >= 1, and prefix.
# Usage: python3 probes/stage434_certs.py                  -> summary on stdout (committed as probes/stage434_certs.out)
#        python3 probes/stage434_certs.py emit-y PATH      -> the per-y Lean file (Task 5)  (retired by Stage 435: use probes/stage435_wbase.py)
#        python3 probes/stage434_certs.py emit-terms DIR   -> DIR/RowNN.lean and DIR.lean (Task 6)  (retired by Stage 435: use probes/stage435_wbase.py)
import os, sys, re, ast, collections
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
from stage431_engine import lean_literal
import stage433_engine2 as E

CLASSIFY = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stage432_classify.out')
SKIND_FUEL = 200        # Lean sKind fuel
CERT_FUEL = 7           # Lean checkSlots depth
ROUND_LIMIT = 400       # symbolic round / slot head-step bound
ENGINE_LIMIT = 5000     # concrete head steps allowed to reach the start engine
VERIFY_ITEMS = 60       # items of every term's stream compared with the prediction

# ---- symbolic terms: nested tuples ('app', f, x), atoms 'S' and 'v<n>' ----
sym_parse = E.sym_parse          # any token other than parentheses is an atom, so 'v0', 'v1', ... parse as atoms
sym_app = E.sym_app
sym_spine = E.sym_spine
sym_head_step = E.sym_head_step

def var(n):
    return 'v' + str(n)

def var_index(a):
    """the Lean var index of an atom 'v<n>', None for 'S'"""
    return int(a[1:]) if a != 'S' else None

def rename(t, m):
    """simultaneous renaming of atoms by the dict m"""
    if isinstance(t, tuple):
        return ('app', rename(t[1], m), rename(t[2], m))
    return m.get(t, t)

def sym_lean_v(t):
    """Stage 433 rendering (round atoms): v0 as Z, v1 as W"""
    return E.sym_lean(rename(t, {'v0': 'Z', 'v1': 'W'}))

def sym_round(ystr):
    """(ry, lsym): y v0 v1 head-reduces in ry steps to v0 applied to lsym (apps order)"""
    t = sym_app(sym_parse(ystr), 'v0', 'v1')
    for steps in range(ROUND_LIMIT + 1):
        h, a = sym_spine(t)
        if h == 'v0':
            return steps, a
        t = sym_head_step(t)
        if t is None:
            raise ValueError(f"round of {ystr}: head normal form with head {h} after {steps} steps")
    raise ValueError(f"round of {ystr}: head not v0 within {ROUND_LIMIT} steps")

def slots(lsym):
    """(sW, sH, rH, gsym): the first slot equal to v1, the first slot head-reducing (rH steps) to v0 applied to gsym"""
    sW = lsym.index('v1')
    for sH, t in enumerate(lsym):
        for rH in range(ROUND_LIMIT + 1):
            h, a = sym_spine(t)
            if h == 'v0':
                return sW, sH, rH, a
            if h != 'S':
                break
            t = sym_head_step(t)
            if t is None:
                break
    raise ValueError("no slot head-reduces to head v0")

def skind(t, fuel=SKIND_FUEL):
    """Lean sKind: ('hnf', k, args) for S with k <= 2 args, ('div', h, args) for head var h, None when out of fuel"""
    for _ in range(fuel):
        h, a = sym_spine(t)
        if h != 'S':
            return ('div', var_index(h), a)
        if len(a) <= 2:
            return ('hnf', len(a), a)
        t = sym_head_step(t)
    return None

def w_alts(ysym, lsym, v):
    """(engine atom e, alternatives) for the W-atom var v (v >= 2), None otherwise; per the Global Constraints"""
    if v < 2:
        return None
    k, e = (v - 2) // 2, v % 2
    succ = [rename(x, {'v0': var(e), 'v1': var(v + 2)}) for x in lsym]
    if k == 0:
        return e, [succ]
    a1 = sym_app(ysym, sym_app('S', 'S', ysym), var(e))
    a2 = sym_app(ysym, var(e), a1)
    return e, [[a1, a2], succ]

def aligned(ax, ay):
    """peel alignment: the shorter list against the tail (drop) of the longer"""
    n = min(len(ax), len(ay))
    return ax[len(ax) - n:], ay[len(ay) - n:]

def unfolded(e, alt, args):
    """sapps (var e) (alt ++ args)"""
    return sym_app(var(e), *alt, *args)

def check_cert(ysym, lsym, fuel, x, xp, cert):
    """Python twin of Lean checkCert: does cert refute the joinability of x and xp (depth budget fuel)?"""
    kx, ky = skind(x), skind(xp)
    if kx is None or ky is None:
        return False
    tag = cert[0]
    if tag == 'arity':
        return kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] != ky[1]
    if tag == 'hnfVsDiv':
        return {kx[0], ky[0]} == {'hnf', 'div'}
    if tag == 'hnfArg':
        _, i, c = cert
        return (kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] == ky[1] and i < kx[1]
                and check_cert(ysym, lsym, fuel, kx[2][i], ky[2][i], c))
    if fuel == 0:
        return False
    if tag == 'peel':
        _, i, c = cert
        if kx[0] != 'div' or ky[0] != 'div':
            return False
        ax, ay = aligned(kx[2], ky[2])
        return i < len(ax) and check_cert(ysym, lsym, fuel - 1, ax[i], ay[i], c)
    if tag in ('unfoldL', 'unfoldR'):
        _, cs = cert
        k, other = (kx, xp) if tag == 'unfoldL' else (ky, x)
        if k[0] != 'div':
            return False
        wa = w_alts(ysym, lsym, k[1])
        if wa is None:
            return False
        e, alts = wa
        if len(cs) != len(alts):
            return False
        for alt, c in zip(alts, cs):
            t = unfolded(e, alt, k[2])
            if not (check_cert(ysym, lsym, fuel - 1, t, other, c) if tag == 'unfoldL'
                    else check_cert(ysym, lsym, fuel - 1, other, t, c)):
                return False
        return True
    return False

def _search(ysym, lsym, x, xp, depth):
    """depth-bounded search (ported from the Stage 434 design check): a certificate or None"""
    kx, ky = skind(x), skind(xp)
    if kx is None or ky is None:
        return None
    if kx[0] == 'hnf' and ky[0] == 'hnf':
        if kx[1] != ky[1]:
            return ('arity',)
        for i, (a, b) in enumerate(zip(kx[2], ky[2])):
            c = _search(ysym, lsym, a, b, depth)
            if c:
                return ('hnfArg', i, c)
        return None
    if kx[0] == 'hnf' or ky[0] == 'hnf':
        return ('hnfVsDiv',)
    if depth == 0:
        return None
    ax, ay = aligned(kx[2], ky[2])
    for i, (a, b) in enumerate(zip(ax, ay)):
        c = _search(ysym, lsym, a, b, depth - 1)
        if c:
            return ('peel', i, c)
    for tag, k, other in (('unfoldL', kx, xp), ('unfoldR', ky, x)):
        wa = w_alts(ysym, lsym, k[1])
        if wa is None:
            continue
        e, alts = wa
        cs = []
        for alt in alts:
            t = unfolded(e, alt, k[2])
            c = (_search(ysym, lsym, t, other, depth - 1) if tag == 'unfoldL'
                 else _search(ysym, lsym, other, t, depth - 1))
            if not c:
                cs = None
                break
            cs.append(c)
        if cs:
            return (tag, cs)
    return None

def find_cert(ysym, lsym, x, xp, maxdepth=CERT_FUEL):
    """iterative deepening: the first certificate found at depth 0, 1, ..., maxdepth (checked by check_cert)"""
    for depth in range(maxdepth + 1):
        c = _search(ysym, lsym, x, xp, depth)
        if c:
            if not check_cert(ysym, lsym, maxdepth, x, xp, c):
                raise AssertionError(f"search produced a certificate the checker rejects: {c}")
            return c
    return None

def cert_depth(c):
    """peels and unfoldings along the deepest branch"""
    tag = c[0]
    if tag in ('arity', 'hnfVsDiv'):
        return 0
    if tag == 'hnfArg':
        return cert_depth(c[2])
    if tag == 'peel':
        return 1 + cert_depth(c[2])
    return 1 + max(cert_depth(k) for k in c[1])

def left_slot(lsym, s):
    """slot s of l Z W_0: v1 (W) renamed to v2"""
    return rename(lsym[s], {'v1': 'v2'})

def right_slot(lsym, t):
    """slot t of l Z' W_0': v0 renamed to v1, v1 to v3"""
    return rename(lsym[t], {'v0': 'v1', 'v1': 'v3'})

def certify(ystr):
    ry, lsym = sym_round(ystr)
    q = len(lsym)
    sW, sH, rH, gsym = slots(lsym)
    ysym = sym_parse(ystr)
    certs = {}
    for d in range(1, q):
        for s in range(q - d):
            c = find_cert(ysym, lsym, left_slot(lsym, s), right_slot(lsym, s + d))
            if c:
                certs[d] = (s, c)
                break
    ok = q >= 3 and all(d in certs for d in range(1, q))
    return {'q': q, 'ry': ry, 'lsym': lsym, 'sW': sW, 'sH': sH, 'rH': rH, 'gsym': gsym, 'certs': certs, 'ok': ok}

# ---- the open terms and their trailing arguments ----
LINE = re.compile(r"^(INSTANCE|MIXED) (.*?) \(s=\d+, p=\d+\) (.*)$")

def classified():
    """[(kind, term, y)] for the 1,101 open-term lines; MIXED lines take their most frequent key"""
    out = []
    for line in open(CLASSIFY):
        m = LINE.match(line)
        if not m:
            continue
        kind, term, rest = m.groups()
        if kind == 'INSTANCE':
            key = ast.literal_eval(rest[:rest.index(') states=') + 1])
        else:
            d = ast.literal_eval(rest[:rest.index('} states=') + 1])
            key = max(d.items(), key=lambda kv: kv[1])[0]
        out.append((kind, term, key[2]))
    return out

def ys_table():
    """the 40 distinct y with their term counts: INSTANCE keys first, then MIXED-only dominant keys, most frequent first"""
    rows = classified()
    count = collections.Counter(y for _, _, y in rows)
    inst = list(dict.fromkeys(y for k, _, y in rows if k == 'INSTANCE'))
    mixed = [y for y in dict.fromkeys(y for k, _, y in rows if k == 'MIXED') if y not in inst]
    order = sorted(inst, key=lambda y: -count[y]) + sorted(mixed, key=lambda y: -count[y])
    return [(y, count[y]) for y in order]

C2 = E.C2
SS = E.SS

def tower_index(x):
    """n with x = T'_n c, or None"""
    n = 0
    while x != C2:
        if x == H.S or H.L[x] != SS:
            return None
        x = H.R[x]
        n += 1
    return n

def engine_state(t, y):
    """(j, b, items earliest-first) when t = F(j+1, b, y) applied to items, else None"""
    sp = H.spine(t)
    if len(sp) < 4 or sp[0] != H.S or sp[3] != y:
        return None
    j, b1 = tower_index(sp[1]), tower_index(sp[2])
    if j is None or b1 is None or b1 < 1:
        return None
    return j, b1 - 1, sp[4:][::-1]

def start_state(T, y):
    """(steps, (j, b), pre earliest-first): the first reduct of T that is F(j+1, b, y) with b >= 1 above items"""
    t = T
    for n in range(ENGINE_LIMIT + 1):
        st = engine_state(t, y)
        if st is not None and st[1] >= 1:
            return n, (st[0], st[1]), st[2]
        t = H.head_step(t)
        if t is None:
            return None
    return None

def concrete_items(T, n):
    """at least n permanent items of T (earliest first), or fewer when T's head reduction stops"""
    K = 400
    while True:
        items = H.permanent_items(T, K)
        if len(items) >= n or K >= 12800:
            return items
        K *= 2

def term_table():
    yinfo = {}
    out = []
    for kind, term, ystr in classified():
        if ystr not in yinfo:
            yinfo[ystr] = certify(ystr)
        r = yinfo[ystr]
        T, y = parse(term), parse(ystr)
        st = start_state(T, y)
        row = {'term': term, 'y': ystr, 's0': None, 'pre': None, 'steps': None, 'ok': False}
        if st is not None:
            steps, s0, pre = st
            row.update(steps=steps, s0=s0, pre=pre)
            items = concrete_items(T, VERIFY_ITEMS)
            row['ok'] = (r['ok'] and len(items) >= VERIFY_ITEMS
                         and E.predicted_stream(pre, s0, VERIFY_ITEMS, y, r['ry']) == items[:VERIFY_ITEMS])
        out.append(row)
    return out

# ---- Lean emission ----
def lean_sterm(t):
    if isinstance(t, tuple):
        return f"(.app {lean_sterm(t[1])} {lean_sterm(t[2])})"
    if t == 'S':
        return ".S"
    return f"(.var {var_index(t)})"

def lean_cert(c):
    tag = c[0]
    if tag in ('arity', 'hnfVsDiv'):
        return '.' + tag
    if tag in ('hnfArg', 'peel'):
        return f"(.{tag} {c[1]} {lean_cert(c[2])})"
    return f"(.{tag} [{', '.join(lean_cert(k) for k in c[1])}])"

def lean_list(xs, render):
    return "[" + ", ".join(render(x) for x in xs) + "]"

def y_name(i):
    return f"y{i:02d}"

def y_decls(i, ystr, r):
    n = y_name(i)
    certs = lean_list([r['certs'][d] for d in range(1, r['q'])], lambda sc: f"({sc[0]}, {lean_cert(sc[1])})")
    return "\n".join([
        f"/-- `{ystr}`: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']} -/",
        f"def {n} : Term := {lean_literal(parse(ystr))}",
        f"def {n}sym : STerm := {lean_sterm(sym_parse(ystr))}",
        f"def {n}l : List STerm := {lean_list(r['lsym'], lean_sterm)}",
        f"def {n}g : List STerm := {lean_list(r['gsym'], lean_sterm)}",
        f"def {n}certs : List (Nat × Cert) := {certs}",
        f"def {n}R : Layer2Round {n} (lOf {n}l) {r['q']} := Layer2Round.ofSym {n} {n}sym {n}l {n}g "
        f"{r['ry']} {r['rH']} {r['q']} {r['sW']} {r['sH']} (by decide) rfl (by decide) (by decide) (by decide) rfl "
        f"(by decide) (by decide) rfl (by decide) (by decide)",
        f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
        f"Layer2Slots.ofCerts {n}R {n}sym (by decide) rfl (by decide) {n}certs (by decide)",
        ""])

def certified_ys(only=None):
    """[(index, y, certify(y))] in ys_table order for the certified y (optionally restricted to the y in only)"""
    out = []
    for i, (ystr, _) in enumerate(ys_table()):
        if only is not None and ystr not in only:
            continue
        r = certify(ystr)
        if r['ok']:
            out.append((i, ystr, r))
    return out

def emit_y_file(path, only=None):
    parts = ["-- Generated by probes/stage434_certs.py emit-y: Layer2Round and Layer2Slots for every certified trailing",
             "-- argument y of probes/stage432_classify.out (index = position in ys_table; the q = 2 y is skipped).",
             "import CombinatorCalculusPlayground.Universality.Certificates", "", "open Term", ""]
    for i, ystr, r in certified_ys(only):
        parts.append(y_decls(i, ystr, r))
        if ystr == E.HOLD_Y:
            parts.append(f"example : {y_name(i)} = holdY := rfl")
            parts.append(f"example : lOf {y_name(i)}l = holdL := by funext Z W; rfl\n")
        if ystr == E.COMP_Y:
            parts.append(f"example : {y_name(i)} = compY := rfl")
            parts.append(f"example : lOf {y_name(i)}l = compL := by funext Z W; rfl\n")
    with open(path, 'w') as f:
        f.write("\n".join(parts))

def kept_and_dropped(table):
    """(kept, dropped): the verified rows, each distinct term once (first occurrence), sorted by leaf count
    (stable); and the distinct terms with no verified row, once each"""
    kept, seen = [], set()
    for r in table:
        if r['ok'] and r['term'] not in seen:
            seen.add(r['term'])
            kept.append(r)
    kept.sort(key=lambda r: H.LV[parse(r['term'])])
    dropped, dseen = [], set()
    for r in table:
        if r['term'] not in seen and r['term'] not in dseen:
            dseen.add(r['term'])
            dropped.append(r)
    return kept, dropped

def term_cross_checks(name, r):
    """Lean examples tying a generated term to the Stage 433 hand instances (hold-out and companion)"""
    t = parse(r['term'])
    if t == parse(E.HOLD_T):
        return [f"example : {name}.T = holdT := rfl", f"example : {name}.y = holdY := rfl",
                f"example : {name}.s₀ = (1, 1) := rfl", f"example : {name}.pre = holdPrefix := rfl", ""]
    if t == parse(E.COMP_T):
        return [f"example : {name}.T = compT := rfl", f"example : {name}.y = compY := rfl",
                f"example : {name}.s₀ = (1, 1) := rfl",
                f"example : {name}.pre = saw2Block compY compL (0, 0) := by decide", ""]
    return []

def emit_term_files(dirpath, table=None):
    """dirpath/RowNN.lean (one per leaf count) and dirpath + '.lean'; each distinct term is emitted once"""
    table = term_table() if table is None else table
    yidx = {ystr: i for i, ystr, _ in certified_ys()}
    yq = {ystr: r['q'] for _, ystr, r in certified_ys()}
    kept, dropped = kept_and_dropped(table)
    os.makedirs(dirpath, exist_ok=True)
    rows = collections.OrderedDict()
    for k, r in enumerate(kept):
        rows.setdefault(H.LV[parse(r['term'])], []).append((k, r))
    modbase = "CombinatorCalculusPlayground.Universality." + os.path.basename(os.path.normpath(dirpath))
    for leaves, rs in rows.items():
        lines = [f"-- Generated by probes/stage434_certs.py emit-terms: the certified open sawtooths with {leaves} leaves.",
                 "import CombinatorCalculusPlayground.Universality.Sawtooth2Y", "", "open Term", ""]
        for k, r in rs:
            yn = y_name(yidx[r['y']])
            pre = lean_list(r['pre'][::-1], lean_literal)       # apps order: latest item first
            j, b = r['s0']
            name = f"t{k:04d}"
            lines.append(f"/-- `{r['term']}` -/")
            lines.append(f"def {name} : Saw2Term := ⟨{lean_literal(parse(r['term']))}, {yn}, lOf {yn}l, {yq[r['y']]}, "
                         f"{yn}R, {yn}S, ({j}, {b}), {pre}, headStepsN_sound (n := {r['steps']}) (by decide)⟩")
            lines.append("")
            lines.extend(term_cross_checks(name, r))
        with open(os.path.join(dirpath, f"Row{leaves}.lean"), 'w') as f:
            f.write("\n".join(lines))
    lines = ["-- Generated by probes/stage434_certs.py emit-terms: every certified open sawtooth of rows 12-16.",
             *[f"import {modbase}.Row{leaves}" for leaves in rows], "", "open Term", ""]
    if dropped:
        lines.append(f"/-! Dropped ({len(dropped)} distinct terms; uncertified y or prefix check failed):")
        lines.extend(f"  `{r['term']}` (y = `{r['y']}`)" for r in dropped)
        lines.append("-/")
        lines.append("")
    for leaves, rs in rows.items():
        lines.append(f"def row{leaves} : List Saw2Term := [{', '.join(f't{k:04d}' for k, _ in rs)}]")
    lines.append("")
    lines.append(f"def allTerms : List Saw2Term := {' ++ '.join(f'row{leaves}' for leaves in rows)}")
    lines.append("")
    # rfl unfolds the 791-element list: the default maxRecDepth (512) is too small
    lines.append("set_option maxRecDepth 8000 in")
    lines.append(f"theorem allTerms_length : allTerms.length = {len(kept)} := rfl")
    lines.append("")
    lines.append("set_option maxRecDepth 8000 in")
    lines.append("/-- The terms of `allTerms`, in order. -/")
    lines.append("theorem allTerms_terms : allTerms.map (·.T) =\n    "
                 + lean_list([parse(r['term']) for r in kept], lean_literal) + " := rfl")
    lines.append("")
    lines.append("/-- **Rows 12–16**: no certified open sawtooth's engine stream ever recurs. -/")
    lines.append("theorem rows12_16_no_recurrence : ∀ t ∈ allTerms, ∀ n p, 1 ≤ p →\n"
                 "    ¬ Joinable (saw2E t.y (saw2St t.s₀ n)) (saw2E t.y (saw2St t.s₀ (n + p))) :=\n"
                 "  fun t _ => t.no_recurrence")
    lines.append("")
    with open(os.path.normpath(dirpath) + ".lean", 'w') as f:
        f.write("\n".join(lines))

# ---- summary ----
def main():
    yt = ys_table()
    rs = {}
    print(f"{len(yt)} distinct trailing arguments over {sum(n for _, n in yt)} open terms")
    for i, (ystr, n) in enumerate(yt):
        r = certify(ystr); rs[ystr] = r
        per_d = " ".join(f"d{d}:s{r['certs'][d][0]}/depth{cert_depth(r['certs'][d][1])}" if d in r['certs'] else f"d{d}:FAIL"
                         for d in range(1, r['q']))
        print(f"{y_name(i)} {n:4d} terms q={r['q']} ry={r['ry']:3d} sW={r['sW']} sH={r['sH']} rH={r['rH']} "
              f"{'OK  ' if r['ok'] else 'FAIL'} {ystr}  {per_d}")
    failing = [y for y in rs if not rs[y]['ok']]
    print(f"CERTIFIED y: {len(yt) - len(failing)}/{len(yt)}")
    for y in failing:
        print(f"  failing y: {y} (q = {rs[y]['q']})")
    print(f"terms with a certified y: {sum(n for y, n in yt if rs[y]['ok'])}/{sum(n for _, n in yt)}")
    t = term_table()
    kept = [r for r in t if r['ok']]
    dropped = [r for r in t if not r['ok']]
    print(f"TERMS: kept {len(kept)}, dropped {len(dropped)} (of {len(t)} lines, {len(set(r['term'] for r in t))} distinct terms;"
          f" kept distinct {len(set(r['term'] for r in kept))})")
    print(f"start states: {dict(sorted(collections.Counter(r['s0'] for r in kept).items()))}")
    print(f"head steps to the start state: max {max(r['steps'] for r in kept)}; prefix lengths: "
          f"{dict(sorted(collections.Counter(len(r['pre']) for r in kept).items()))}")
    for r in dropped:
        why = ('uncertified y' if not rs[r['y']]['ok'] else
               'no start engine' if r['s0'] is None else 'prefix check failed')
        print(f"  dropped: {r['term']}  y = {r['y']}  ({why})")

if __name__ == '__main__':
    if len(sys.argv) >= 2 and sys.argv[1] in ('emit-y', 'emit-terms'):
        print("retired by Stage 435: use probes/stage435_wbase.py emit-y / emit-terms")
        sys.exit(2)
    else:
        main()
