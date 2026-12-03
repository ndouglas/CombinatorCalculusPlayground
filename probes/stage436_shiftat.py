# Stage 436: layered certificates with the engShift rule (ShiftAt y d, closed under d + q and q - d).
# A layer (d, s, c) proves ShiftAt y d from a certificate c that slot s of l Z W_0 and slot s + d of l Z' W_0' are not
# joinable; c may use the seventh rule engShift (both heads engine atoms v0/v1, argument-count gap mod q in D), where D
# is the list of distances proved by the earlier layers, closed under q - d (closeD).  The layers prove the base case
# when q - 2 ends up in D.  check_cert / _search / find_cert are COPIES of probes/stage434_certs.py's with the D, q
# parameters and the engShift clause (checked before the fuel == 0 return, as in Lean); check_layers / close_d are the
# twins of Lean checkLayers / closeD (Universality/Certificates.lean).  certify2: Stage 435's certify1 first (routes
# shift / direct), then certify_layers (route layers; else route wlayers: the direct W-base pair under the final D,
# check_layers_w = Lean checkLayersW — the q = 2 route, Task 3b).
# Usage: python3 probes/stage436_shiftat.py                     -> summary on stdout (committed as probes/stage436_shiftat.out)
#        python3 probes/stage436_shiftat.py census N            -> y-census through N leaves (classes incl. ok:layers, ok:wlayers)
#        python3 probes/stage436_shiftat.py emit-examples PATH  -> the Lean file of the four layered examples
import os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage435_wbase as W
from stage417_decreasing import parse
from stage431_engine import lean_literal

CERT_FUEL = C.CERT_FUEL     # Lean checkLayers checks every layer at fuel 7

# the three layered examples (pinned in probes/test_stage436_shiftat.py): the first y in terms(n) order (n = 5 ..)
# certified by layers only, via the q - d closure alone (Y_SYM) and via engShift (Y_ENG1, Y_ENG2)
Y_SYM = 'S (S S S) (S (S S)) (S (S S))'
Y_ENG1 = 'S S (S S) (S S) (S (S S) S)'
Y_ENG2 = 'S S S S (S S) (S (S S) S)'
# Task 3b: the first q = 2 y (terms(n) order, n = 5 ..) with certify1 failing and route wlayers (layer d = 1 gives
# D = [1]; the direct W-base certificate uses engShift)
Y_Q2 = 'S S (S S S (S (S S)) S)'
EXAMPLES = [Y_SYM, Y_ENG1, Y_ENG2, Y_Q2]

def residue(n, q):
    """Lean n % q (n % 0 = n)"""
    return n % q if q else n

def eng_shift_ok(D, q, kx, ky):
    """the engShift clause on two sKind results"""
    return (kx[0] == 'div' and ky[0] == 'div' and kx[1] is not None and ky[1] is not None
            and kx[1] < 2 and ky[1] < 2 and residue(abs(len(kx[2]) - len(ky[2])), q) in D)

def check_cert(D, q, ysym, lsym, fuel, x, xp, cert):
    """Python twin of Lean checkCert D q: does cert refute the joinability of x and xp (depth budget fuel)?"""
    kx, ky = C.skind(x), C.skind(xp)
    if kx is None or ky is None:
        return False
    tag = cert[0]
    if tag == 'arity':
        return kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] != ky[1]
    if tag == 'hnfVsDiv':
        return {kx[0], ky[0]} == {'hnf', 'div'}
    if tag == 'engShift':
        return eng_shift_ok(D, q, kx, ky)
    if tag == 'hnfArg':
        _, i, c = cert
        return (kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] == ky[1] and i < kx[1]
                and check_cert(D, q, ysym, lsym, fuel, kx[2][i], ky[2][i], c))
    if fuel == 0:
        return False
    if tag == 'peel':
        _, i, c = cert
        if kx[0] != 'div' or ky[0] != 'div':
            return False
        ax, ay = C.aligned(kx[2], ky[2])
        return i < len(ax) and check_cert(D, q, ysym, lsym, fuel - 1, ax[i], ay[i], c)
    if tag in ('unfoldL', 'unfoldR'):
        _, cs = cert
        k, other = (kx, xp) if tag == 'unfoldL' else (ky, x)
        if k[0] != 'div':
            return False
        wa = C.w_alts(ysym, lsym, k[1])
        if wa is None:
            return False
        e, alts = wa
        if len(cs) != len(alts):
            return False
        for alt, c in zip(alts, cs):
            t = C.unfolded(e, alt, k[2])
            if not (check_cert(D, q, ysym, lsym, fuel - 1, t, other, c) if tag == 'unfoldL'
                    else check_cert(D, q, ysym, lsym, fuel - 1, other, t, c)):
                return False
        return True
    return False

def _search(D, q, ysym, lsym, x, xp, depth):
    """depth-bounded search (Stage 434's, plus the engShift move): a certificate or None"""
    kx, ky = C.skind(x), C.skind(xp)
    if kx is None or ky is None:
        return None
    if kx[0] == 'hnf' and ky[0] == 'hnf':
        if kx[1] != ky[1]:
            return ('arity',)
        for i, (a, b) in enumerate(zip(kx[2], ky[2])):
            c = _search(D, q, ysym, lsym, a, b, depth)
            if c:
                return ('hnfArg', i, c)
        return None
    if kx[0] == 'hnf' or ky[0] == 'hnf':
        return ('hnfVsDiv',)
    if eng_shift_ok(D, q, kx, ky):
        return ('engShift',)
    if depth == 0:
        return None
    ax, ay = C.aligned(kx[2], ky[2])
    for i, (a, b) in enumerate(zip(ax, ay)):
        c = _search(D, q, ysym, lsym, a, b, depth - 1)
        if c:
            return ('peel', i, c)
    for tag, k, other in (('unfoldL', kx, xp), ('unfoldR', ky, x)):
        wa = C.w_alts(ysym, lsym, k[1])
        if wa is None:
            continue
        e, alts = wa
        cs = []
        for alt in alts:
            t = C.unfolded(e, alt, k[2])
            c = (_search(D, q, ysym, lsym, t, other, depth - 1) if tag == 'unfoldL'
                 else _search(D, q, ysym, lsym, other, t, depth - 1))
            if not c:
                cs = None
                break
            cs.append(c)
        if cs:
            return (tag, cs)
    return None

def find_cert(D, q, ysym, lsym, x, xp, maxdepth=CERT_FUEL):
    """iterative deepening: the first certificate found at depth 0, 1, ..., maxdepth (checked by check_cert)"""
    for depth in range(maxdepth + 1):
        c = _search(D, q, ysym, lsym, x, xp, depth)
        if c:
            if not check_cert(D, q, ysym, lsym, maxdepth, x, xp, c):
                raise AssertionError(f"search produced a certificate the checker rejects: {c}")
            return c
    return None

def cert_depth(c):
    """peels and unfoldings along the deepest branch (engShift is a leaf)"""
    tag = c[0]
    if tag in ('arity', 'hnfVsDiv', 'engShift'):
        return 0
    if tag == 'hnfArg':
        return cert_depth(c[2])
    if tag == 'peel':
        return 1 + cert_depth(c[2])
    return 1 + max(cert_depth(k) for k in c[1])

def has_engshift(c):
    if c[0] == 'engShift':
        return True
    if c[0] in ('hnfArg', 'peel'):
        return has_engshift(c[2])
    if c[0] in ('unfoldL', 'unfoldR'):
        return any(has_engshift(k) for k in c[1])
    return False

# ---- layers ----
def ins_d(q, D, e):
    """Lean insD: append e when 1 <= e < q and e is absent"""
    return D + [e] if 1 <= e < q and e not in D else list(D)

def close_d(q, D, d):
    """Lean closeD: insert d, then q - d (Lean natural subtraction)"""
    return ins_d(q, ins_d(q, D, d), max(q - d, 0))

def check_layers(ysym, lsym, q, certs, D=None):
    """Python twin of Lean checkLayers ysym lsym q D certs (D = [] by default)"""
    D = [] if D is None else D
    for d, s, c in certs:
        if not (1 <= d <= q - 1 and s + d < q
                and check_cert(D, q, ysym, lsym, CERT_FUEL, C.left_slot(lsym, s), C.right_slot(lsym, s + d), c)):
            return False
        D = close_d(q, D, d)
    return (q - 2) in D

def check_layers_w(ysym, lsym, q, certs, c, D=None):
    """Python twin of Lean checkLayersW ysym lsym q D certs c (D = [] by default): the layers as in check_layers,
    then the direct W-base pair (wbase_left(ysym), v3) refuted by c under the final D"""
    D = [] if D is None else D
    for d, s, c1 in certs:
        if not (1 <= d <= q - 1 and s + d < q
                and check_cert(D, q, ysym, lsym, CERT_FUEL, C.left_slot(lsym, s), C.right_slot(lsym, s + d), c1)):
            return False
        D = close_d(q, D, d)
    return check_cert(D, q, ysym, lsym, CERT_FUEL, W.wbase_left(ysym), 'v3', c)

def certify_layers(ystr, max_q=None):
    """the layered fixpoint search (any q >= 2): grow D one distance at a time until a full pass adds nothing or `q - 2 in D`.
    route 'layers' iff q - 2 in D (q >= 3); otherwise route 'wlayers' iff the direct W-base pair has a certificate
    under the final D (Lean checkLayersW; the only route for q = 2).  ok iff a route was found.
    max_q (optional) skips the search for q > max_q (ok False, 'skipped' True)."""
    ry, lsym = C.sym_round(ystr)
    q = len(lsym)
    ysym = C.sym_parse(ystr)
    D, layers = [], []
    skipped = max_q is not None and q > max_q
    if q >= 2 and not skipped:
        changed = True
        while changed and (q - 2) not in D:
            changed = False
            for d in range(1, q):
                if d in D:
                    continue
                for s in range(q - d):
                    c = find_cert(D, q, ysym, lsym, C.left_slot(lsym, s), C.right_slot(lsym, s + d))
                    if c:
                        layers.append((d, s, c))
                        D = close_d(q, D, d)
                        changed = True
                        break
                if (q - 2) in D:
                    break
    route, cert = None, None
    if q >= 3 and (q - 2) in D:
        route = 'layers'
        if not check_layers(ysym, lsym, q, layers):
            raise AssertionError(f"layered search produced layers the checker rejects: {ystr} {layers}")
    elif q >= 2 and not skipped and D:      # with D = [] this is certify1's direct search, which already failed
        cert = find_cert(D, q, ysym, lsym, W.wbase_left(ysym), 'v3')
        if cert:
            route = 'wlayers'
            if not check_layers_w(ysym, lsym, q, layers, cert):
                raise AssertionError(f"wlayers search produced a certificate the checker rejects: {ystr} {layers} {cert}")
    return {'q': q, 'ry': ry, 'lsym': lsym, 'layers': layers, 'D': D, 'route': route, 'cert': cert,
            'ok': route is not None, 'skipped': skipped}

def certify2(ystr):
    """certify1 (routes shift / direct), then the layered search (routes layers / wlayers)"""
    r = W.certify1(ystr)
    if r['ok']:
        return dict(r)
    rl = certify_layers(ystr)
    out = dict(r)
    out.update(layers=rl['layers'], D=rl['D'], ok=rl['ok'], route=rl['route'], cert=rl['cert'])
    return out

def classify2(ystr):
    """Stage 435's classes, with ok:layers / ok:wlayers tried when certify1 leaves y uncertified"""
    k = W.classify(ystr)
    if k == 'uncertified':
        r = certify_layers(ystr)
        if r['ok']:
            return f"ok:{r['route']}"
    return k

def census(N, report=None):
    t = collections.Counter()
    for n in range(1, N + 1):
        for y in W.terms(n):
            t[(n, classify2(y))] += 1
        if report:
            report(n, t)
    return t

def scan_examples(nmin=5, nmax=10, max_q=12):
    """(y_sym, [y_eng ...], y_w): the first layers-only y via closure alone, the first two via engShift, and the
    first y of route wlayers (q <= max_q) -- Task 3's three examples and Y_Q2"""
    ysym_, yeng, yw = None, [], None
    for n in range(nmin, nmax + 1):
        for y in W.terms(n):
            if W.classify(y) != 'uncertified':
                continue
            r = certify_layers(y, max_q=max_q)
            if r['route'] == 'wlayers':
                yw = yw or y
            elif r['route'] == 'layers':
                eng = any(has_engshift(c) for _, _, c in r['layers'])
                if eng and len(yeng) < 2:
                    yeng.append(y)
                elif not eng and ysym_ is None:
                    ysym_ = y
            if ysym_ is not None and len(yeng) == 2 and yw is not None:
                return ysym_, yeng, yw
    return ysym_, yeng, yw

# ---- Lean emission ----
def lean_cert(c):
    tag = c[0]
    if tag in ('arity', 'hnfVsDiv', 'engShift'):
        return '.' + tag
    if tag in ('hnfArg', 'peel'):
        return f"(.{tag} {c[1]} {lean_cert(c[2])})"
    return f"(.{tag} [{', '.join(lean_cert(k) for k in c[1])}])"

def lean_layers(layers):
    return C.lean_list(layers, lambda l: f"({l[0]}, {l[1]}, {lean_cert(l[2])})")

def example_name(i):
    return f"yL{i:02d}"

def example_decls(i, ystr, r):
    n = example_name(i)
    return "\n".join([
        f"/-- `{ystr}`: q = {r['q']}, ry = {r['ry']}, sW = {r['sW']}, sH = {r['sH']}, rH = {r['rH']}; "
        f"layers (d, s) = {[(d, s) for d, s, _ in r['layers']]}, D = {r['D']} -/",
        f"def {n} : Term := {lean_literal(parse(ystr))}",
        f"def {n}sym : STerm := {C.lean_sterm(C.sym_parse(ystr))}",
        f"def {n}l : List STerm := {C.lean_list(r['lsym'], C.lean_sterm)}",
        f"def {n}g : List STerm := {C.lean_list(r['gsym'], C.lean_sterm)}",
        f"def {n}R : Layer2Round {n} (lOf {n}l) {r['q']} := Layer2Round.ofSym {n} {n}sym {n}l {n}g "
        f"{r['ry']} {r['rH']} {r['q']} {r['sW']} {r['sH']} (by decide) rfl (by decide) (by decide) (by decide) rfl "
        f"(by decide) (by decide) rfl (by decide) (by decide)",
        f"def {n}certs : List (Nat × Nat × Cert) := {lean_layers(r['layers'])}",
    ] + ([
        f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
        f"Layer2Slots.ofLayers {n}R {n}sym (by decide) rfl (by decide) (by decide) {n}certs (by decide)",
    ] if r['route'] == 'layers' else [
        f"def {n}cert : Cert := {lean_cert(r['cert'])}",
        f"theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := "
        f"Layer2Slots.ofWLayers {n}R {n}sym (by decide) rfl (by decide) {n}certs {n}cert (by decide)",
    ]) + [""])

def emit_examples(path, ys=None):
    ys = EXAMPLES if ys is None else ys
    parts = ["-- Generated by probes/stage436_shiftat.py emit-examples: four trailing arguments y certified by layered",
             "-- certificates only (Stage 436): yL00 by the q - d closure alone, yL01 and yL02 with the engShift rule",
             "-- (Layer2Slots.ofLayers), yL03 (q = 2) by a layer d = 1 and the direct W-base pair under D = [1]",
             "-- (Layer2Slots.ofWLayers).",
             "import CombinatorCalculusPlayground.Universality.Certificates", "", "open Term", ""]
    for i, ystr in enumerate(ys):
        r = certify2(ystr)
        if r['route'] not in ('layers', 'wlayers'):
            raise ValueError(f"{ystr}: route {r['route']}, not layers / wlayers")
        parts.append(example_decls(i, ystr, r))
    with open(path, 'w') as f:
        f.write("\n".join(parts))

# ---- summary ----
def main():
    yt = C.ys_table()
    print(f"{len(yt)} distinct trailing arguments over {sum(n for _, n in yt)} open terms (certify2 routes)")
    routes = collections.Counter()
    for i, (ystr, n) in enumerate(yt):
        r = certify2(ystr)
        routes[r['route']] += 1
        print(f"{C.y_name(i)} {n:4d} terms q={r['q']} ry={r['ry']:3d} {r['route'] or 'FAIL':6} {ystr}")
    print(f"routes: {dict(sorted(routes.items(), key=lambda kv: str(kv[0])))}")
    print("layered examples (certify1 fails; certify_layers succeeds):")
    for i, ystr in enumerate(EXAMPLES):
        r = certify2(ystr)
        print(f"  {example_name(i)} q={r['q']} route {r['route']} D={r['D']} {ystr}")
        for d, s, c in r['layers']:
            print(f"    layer d={d} s={s} depth {cert_depth(c)}{' engShift' if has_engshift(c) else ''}: {c}")
        if r['route'] == 'wlayers':
            c = r['cert']
            print(f"    W-base pair depth {cert_depth(c)}{' engShift' if has_engshift(c) else ''}: {c}")

if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'census':
        census(int(sys.argv[2]), lambda n, t: print(
            f"n={n:2d} {dict(sorted((k, v) for (m, k), v in t.items() if m == n))}", flush=True))
    elif len(sys.argv) >= 3 and sys.argv[1] == 'emit-examples':
        emit_examples(sys.argv[2])
    else:
        main()
