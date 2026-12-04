# Stage 435: one certificate per trailing argument y (Theorem S'' with a single base-case hypothesis).
# The Lean proof needs only the shift certificate at distance d = q - 2 (slots s = 0, 1), and the q = 2 family is
# certified directly on the pair (wbase_left(y), v3): the symbolic unfolding Z a (y Z a), a = y (S S y) Z, of
# W(0, y, Z) against the W-atom v3 = saw2W b' y Z'.  Builds on probes/stage434_certs.py (checker, search, tables).
# Usage: python3 probes/stage435_wbase.py                -> summary on stdout (committed as probes/stage435_wbase.out)
#        python3 probes/stage435_wbase.py census N       -> y-census through N leaves
#        python3 probes/stage435_wbase.py emit-y PATH    -> the per-y Lean file
#        python3 probes/stage435_wbase.py emit-terms DIR -> DIR/RowNN.lean and DIR.lean
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage416_hc as H
from stage417_decreasing import parse
from stage431_engine import lean_literal
import stage433_engine2 as E

def wbase_left(ysym):
    """Z a (y Z a) with a = y (S S y) Z and Z = v0"""
    a = C.sym_app(ysym, C.sym_app('S', 'S', ysym), 'v0')
    return C.sym_app('v0', a, C.sym_app(ysym, 'v0', a))

def wbase_right1(ysym):
    """W(1, y, Z') as a closed term: S S c y Z' with c = S (S S) (S S) and Z' = v1 (no W-atom); Stage 439"""
    c = C.sym_app('S', C.sym_app('S', 'S'), C.sym_app('S', 'S'))
    return C.sym_app(C.sym_app('S', 'S'), c, ysym, 'v1')

def certify1(ystr):
    ry, lsym = C.sym_round(ystr)
    q = len(lsym)
    sW, sH, rH, gsym = C.slots(lsym)
    ysym = C.sym_parse(ystr)
    route, cert = None, None
    if q >= 3:
        for s in (0, 1):
            c = C.find_cert(ysym, lsym, C.left_slot(lsym, s), C.right_slot(lsym, s + q - 2))
            if c:
                route, cert = 'shift', (s, c)
                break
    if route is None and q >= 2:
        c = C.find_cert(ysym, lsym, wbase_left(ysym), 'v3')
        if c:
            route, cert = 'direct', c
    return {'q': q, 'ry': ry, 'lsym': lsym, 'sW': sW, 'sH': sH, 'rH': rH, 'gsym': gsym,
            'route': route, 'cert': cert, 'ok': q >= 2 and route is not None}

ERRORS = [('head normal form with head S', 'round:hnf'), ('head normal form with head v1', 'round:Whead'),
          ('not v0 within', 'round:limit'), ('no slot head-reduces', 'slots:noH'), ("'v1' is not in list", 'slots:noW')]

def classify(ystr):
    try:
        r = certify1(ystr)
    except ValueError as e:
        for fragment, name in ERRORS:
            if fragment in str(e):
                return name
        raise
    # unreachable: C.slots raises first for q <= 1 (q = 0 has no v1; q = 1's only slot is v1, which has no S head)
    if r['q'] < 2:
        return 'q<2'
    return f"ok:{r['route']}" if r['ok'] else 'uncertified'

def terms(n):
    """all S-terms with n leaves, as strings (apps left-nested, parenthesised when an argument)"""
    if n == 1:
        return ['S']
    return [f'{f} {x if x == "S" else f"({x})"}' for k in range(1, n) for f in terms(k) for x in terms(n - k)]

def census(N, report=None):
    t = collections.Counter()
    for n in range(1, N + 1):
        for y in terms(n):
            t[(n, classify(y))] += 1
        if report:
            report(n, t)
    return t

# ---- the open terms with certify1 ----
def term_table():
    yinfo = {}
    out = []
    for kind, term, ystr in C.classified():
        if ystr not in yinfo:
            yinfo[ystr] = certify1(ystr)
        r = yinfo[ystr]
        T, y = parse(term), parse(ystr)
        st = C.start_state(T, y)
        row = {'term': term, 'y': ystr, 's0': None, 'pre': None, 'steps': None, 'ok': False}
        if st is not None:
            steps, s0, pre = st
            row.update(steps=steps, s0=s0, pre=pre)
            items = C.concrete_items(T, C.VERIFY_ITEMS)
            row['ok'] = (r['ok'] and len(items) >= C.VERIFY_ITEMS
                         and E.predicted_stream(pre, s0, C.VERIFY_ITEMS, y, r['ry']) == items[:C.VERIFY_ITEMS])
        out.append(row)
    return out

def kept_and_dropped(table=None):
    return C.kept_and_dropped(term_table() if table is None else table)

# ---- Lean emission ----
def y_decls(i, ystr, r):
    n = C.y_name(i)
    lines = [
        f"/-- `{ystr}`: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']} -/",
        f"def {n} : Term := {lean_literal(parse(ystr))}",
        f"def {n}sym : STerm := {C.lean_sterm(C.sym_parse(ystr))}",
        f"def {n}l : List STerm := {C.lean_list(r['lsym'], C.lean_sterm)}",
        f"def {n}g : List STerm := {C.lean_list(r['gsym'], C.lean_sterm)}"]
    if r['route'] == 'shift':
        s, c = r['cert']
        lines.append(f"def {n}cert : Nat × Cert := ({s}, {C.lean_cert(c)})")
    else:
        lines.append(f"def {n}cert : Cert := {C.lean_cert(r['cert'])}")
    lines.append(
        f"def {n}R : Layer2Round {n} (lOf {n}l) {r['q']} := Layer2Round.ofSym {n} {n}sym {n}l {n}g "
        f"{r['ry']} {r['rH']} {r['q']} {r['sW']} {r['sH']} (by decide) rfl (by decide) (by decide) (by decide) rfl "
        f"(by decide) (by decide) rfl (by decide) (by decide)")
    if r['route'] == 'shift':
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofShiftCert {n}R {n}sym (by decide) rfl (by decide) (by decide) "
                     f"{n}cert.1 {n}cert.2 (by decide)")
    else:
        lines.append(f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
                     f"Layer2Slots.ofWCert {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)")
    lines.append("")
    return "\n".join(lines)

def certified_ys():
    """[(index, y, certify1(y))] in ys_table order for the certified y"""
    out = []
    for i, (ystr, _) in enumerate(C.ys_table()):
        r = certify1(ystr)
        if r['ok']:
            out.append((i, ystr, r))
    return out

def emit_y_file(path):
    parts = ["-- Generated by probes/stage435_wbase.py emit-y: Layer2Round and Layer2Slots (one certificate per y: the shift",
             "-- certificate at d = q - 2, or the direct W-base certificate) for every certified trailing argument y of",
             "-- probes/stage432_classify.out (index = position in ys_table).",
             "import CombinatorCalculusPlayground.Universality.Certificates", "", "open Term", ""]
    for i, ystr, r in certified_ys():
        parts.append(y_decls(i, ystr, r))
        if ystr == E.HOLD_Y:
            parts.append(f"example : {C.y_name(i)} = holdY := rfl")
            parts.append(f"example : lOf {C.y_name(i)}l = holdL := by funext Z W; rfl\n")
        if ystr == E.COMP_Y:
            parts.append(f"example : {C.y_name(i)} = compY := rfl")
            parts.append(f"example : lOf {C.y_name(i)}l = compL := by funext Z W; rfl\n")
    with open(path, 'w') as f:
        f.write("\n".join(parts))

def emit_term_files(dirpath, table=None):
    """dirpath/RowNN.lean (one per leaf count) and dirpath + '.lean'; each distinct term is emitted once"""
    table = term_table() if table is None else table
    cys = certified_ys()
    yidx = {ystr: i for i, ystr, _ in cys}
    yq = {ystr: r['q'] for _, ystr, r in cys}
    kept, dropped = C.kept_and_dropped(table)
    os.makedirs(dirpath, exist_ok=True)
    rows = collections.OrderedDict()
    for k, r in enumerate(kept):
        rows.setdefault(H.LV[parse(r['term'])], []).append((k, r))
    modbase = "CombinatorCalculusPlayground.Universality." + os.path.basename(os.path.normpath(dirpath))
    for leaves, rs in rows.items():
        lines = [f"-- Generated by probes/stage435_wbase.py emit-terms: the certified open sawtooths with {leaves} leaves.",
                 "import CombinatorCalculusPlayground.Universality.Sawtooth2Y", "", "open Term", ""]
        for k, r in rs:
            yn = C.y_name(yidx[r['y']])
            pre = C.lean_list(r['pre'][::-1], lean_literal)       # apps order: latest item first
            j, b = r['s0']
            name = f"t{k:04d}"
            lines.append(f"/-- `{r['term']}` -/")
            lines.append(f"def {name} : Saw2Term := ⟨{lean_literal(parse(r['term']))}, {yn}, lOf {yn}l, {yq[r['y']]}, "
                         f"{yn}R, {yn}S, ({j}, {b}), {pre}, headStepsN_sound (n := {r['steps']}) (by decide)⟩")
            lines.append("")
            lines.extend(C.term_cross_checks(name, r))
        with open(os.path.join(dirpath, f"Row{leaves}.lean"), 'w') as f:
            f.write("\n".join(lines))
    lines = ["-- Generated by probes/stage435_wbase.py emit-terms: every certified open sawtooth of rows 12-16.",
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
    # rfl unfolds the long list: the default maxRecDepth (512) is too small
    lines.append("set_option maxRecDepth 8000 in")
    lines.append(f"theorem allTerms_length : allTerms.length = {len(kept)} := rfl")
    lines.append("")
    lines.append("set_option maxRecDepth 8000 in")
    lines.append("/-- The terms of `allTerms`, in order. -/")
    lines.append("theorem allTerms_terms : allTerms.map (·.T) =\n    "
                 + C.lean_list([parse(r['term']) for r in kept], lean_literal) + " := rfl")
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
    yt = C.ys_table()
    rs = {}
    print(f"{len(yt)} distinct trailing arguments over {sum(n for _, n in yt)} open terms")
    for i, (ystr, n) in enumerate(yt):
        r = certify1(ystr); rs[ystr] = r
        depth = C.cert_depth(r['cert'][1] if r['route'] == 'shift' else r['cert']) if r['ok'] else '-'
        print(f"{C.y_name(i)} {n:4d} terms q={r['q']} ry={r['ry']:3d} sW={r['sW']} sH={r['sH']} rH={r['rH']} "
              f"{r['route'] or 'FAIL':6} depth {depth} {ystr}")
    failing = [y for y in rs if not rs[y]['ok']]
    print(f"CERTIFIED y: {len(yt) - len(failing)}/{len(yt)}")
    t = term_table()
    kept, dropped = C.kept_and_dropped(t)
    print(f"TERMS: kept {len(kept)}, dropped {len(dropped)} ({len(t)} lines, {len(set(r['term'] for r in t))} distinct terms)")
    print(f"start states: {dict(sorted(collections.Counter(r['s0'] for r in kept).items()))}")
    print(f"head steps to the start state: max {max(r['steps'] for r in kept)}; prefix lengths: "
          f"{dict(sorted(collections.Counter(len(r['pre']) for r in kept).items()))}")
    for r in dropped:
        print(f"  dropped: {r['term']}  y = {r['y']}")

if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'census':
        census(int(sys.argv[2]), lambda n, t: print(
            f"n={n:2d} {dict(sorted((k, v) for (m, k), v in t.items() if m == n))}", flush=True))
    elif len(sys.argv) >= 3 and sys.argv[1] == 'emit-y':
        emit_y_file(sys.argv[2])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'emit-terms':
        emit_term_files(sys.argv[2])
    else:
        main()
