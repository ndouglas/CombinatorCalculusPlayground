# Stage 441: engine unfolding in the certificate language -- the Python twin of Lean checkCertE
# (Universality/Certificates.lean, section "Engine unfolding"), aligned case by case.
# A certificate is checked under an atom TABLE tab (a list of kinds: ('eng',) an engine saw2F j b y, b >= 1;
# ('w', e, pos) a W-term saw2W m y Z_e over the engine atom e, m >= 1 when pos); atom n is 'v<n>', kind tab[n].
# Conventions (Task 1 report §8, mirrored here):
#   * w_alts_e (Lean wAltsE): for tab[v] = ('w', e, pos) the alternatives [[A1, A2], succ] (pos False) or [succ]
#     (pos True) -- the zero tower first; succ = lsym renamed v0 -> v_e, v1 -> v_len(tab); the table ALWAYS gets
#     ('w', e, False) appended; e is read from the table (not v % 2).
#   * eng_alt (Lean engAlt): for tab[e] = ('eng',) the round lsym renamed v0 -> v_L, v1 -> v_(L+1), L = len(tab),
#     and the table extended by ('eng',), ('w', L, True); the unfolded side is sapps (var L) (round ++ as).
#   * engShift needs both heads ('eng',) in the table (not h < 2); unfoldL/R need a ('w', ..) head; unfoldEL/ER an
#     ('eng',) head; a head outside the table fails every kind-guarded rule.
#   * fuel: peel, epeel, unfoldL/R, unfoldEL/ER consume one unit; hnfArg and the leaves none.  FUEL_E = Lean fuelE.
# Certificates: Stage 437's tuples plus ('unfoldEL', c) / ('unfoldER', c) (one sub-certificate).
# search_e = Stage 437's search read over the table plus the engine-unfold moves (unfoldEL, then unfoldER) on a side
# whose head is an ('eng',) atom.  Move order (fix round): the non-witness rules (arity, hnfArg, hnfVsDiv, engShift,
# peel, unfoldL/R), then the engine unfolds, and only then the template-witness rules (ehnfVsDiv, epeel, through
# T.ekind); find_cert_e = iterative deepening to FUEL_E in two passes, the first with no witness rule at all (so a
# witness-free certificate wins whenever one exists), the second (only if the first fails and T.WITNESSES) with them;
# the result re-checked by check_cert_e.  Search-only memos (capped): sKind per term (per call), and the largest
# failed depth per hash of (tab, x, xp) (per pass; failure is monotone in depth; a hash collision can only prune,
# never accept -- the checker re-checks).  NODE_BUDGET bounds one pass (a failing y at depth 12 costs ~130-140k
# nodes, 1.4-5.5 s); exhaustion counts as no certificate from that pass (STATS['closedE-budget']).
# Usage: imported by probes/stage437_templates.py (route closedE, check_route, census-e) and the tests
# probes/test_stage441_unfold.py.
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage436_shiftat as S6
import stage437_templates as T

ENG, W = 'eng', 'w'
TAB0 = [(ENG,), (ENG,)]         # the W-base pair's table: v0 = Z, v1 = Z' (Lean [.eng, .eng])
FUEL_E = 12                     # Lean fuelE

def _kind(tab, v):
    """Lean tab[v]? (None outside the table or for a non-variable head)"""
    return tab[v] if v is not None and 0 <= v < len(tab) else None

def round_at(lsym, a, b):
    """Lean roundAt lsym a b: lsym with v0 -> v_a, v1 -> v_b (simultaneous)"""
    return [C.rename(t, {'v0': C.var(a), 'v1': C.var(b)}) for t in lsym]

def w_alts_e(ysym, lsym, tab, v):
    """Lean wAltsE: (e, alternatives, tab') for a W-atom v (tab[v] = ('w', e, pos)), else None"""
    k = _kind(tab, v)
    if k is None or k[0] != W:
        return None
    _, e, pos = k
    succ = round_at(lsym, e, len(tab))
    a1 = C.sym_app(ysym, C.sym_app('S', 'S', ysym), C.var(e))
    a2 = C.sym_app(ysym, C.var(e), a1)
    return e, ([succ] if pos else [[a1, a2], succ]), tab + [(W, e, False)]

def eng_alt(lsym, tab, e):
    """Lean engAlt: (round, tab') for an engine atom e (tab[e] = ('eng',)), else None"""
    k = _kind(tab, e)
    if k is None or k[0] != ENG:
        return None
    L = len(tab)
    return round_at(lsym, L, L + 1), tab + [(ENG,), (W, L, True)]

def eng_shift_ok_e(D, q, tab, kx, ky):
    """the engShift clause over a table: both heads engine atoms, the length difference's residue in D"""
    return (kx[0] == 'div' and ky[0] == 'div' and _kind(tab, kx[1]) == (ENG,) and _kind(tab, ky[1]) == (ENG,)
            and S6.residue(abs(len(kx[2]) - len(ky[2])), q) in D)

def check_cert_e(D, q, ysym, lsym, tab, fuel, x, xp, cert):
    """Python twin of Lean checkCertE D q ysym lsym tab fuel x xp cert"""
    tag = cert[0]
    if tag in ('unfoldL', 'unfoldR'):
        if fuel == 0:
            return False
        _, cs = cert
        k, other = (C.skind(x), xp) if tag == 'unfoldL' else (C.skind(xp), x)
        if k is None or k[0] != 'div':
            return False
        wa = w_alts_e(ysym, lsym, tab, k[1])
        if wa is None:
            return False
        e, alts, tab1 = wa
        if len(cs) != len(alts):                        # Lean checkAltsE: mismatched lengths -> false
            return False
        for alt, c in zip(alts, cs):
            t = C.unfolded(e, alt, k[2])
            if not (check_cert_e(D, q, ysym, lsym, tab1, fuel - 1, t, other, c) if tag == 'unfoldL'
                    else check_cert_e(D, q, ysym, lsym, tab1, fuel - 1, other, t, c)):
                return False
        return True
    if tag in ('unfoldEL', 'unfoldER'):
        if fuel == 0:
            return False
        _, c = cert
        k = C.skind(x if tag == 'unfoldEL' else xp)
        if k is None or k[0] != 'div':
            return False
        ea = eng_alt(lsym, tab, k[1])
        if ea is None:
            return False
        rnd, tab1 = ea
        t = C.unfolded(len(tab), rnd, k[2])             # sapps (var tab.length) (round ++ as)
        return (check_cert_e(D, q, ysym, lsym, tab1, fuel - 1, t, xp, c) if tag == 'unfoldEL'
                else check_cert_e(D, q, ysym, lsym, tab1, fuel - 1, x, t, c))
    if tag == 'ehnfVsDiv':
        _, w = cert
        kx, ky = C.skind(x), C.skind(xp)
        return ((kx is not None and kx[0] == 'hnf' and T.e_kind(xp, w) is not None)
                or (ky is not None and ky[0] == 'hnf' and T.e_kind(x, w) is not None))
    if tag == 'epeel':
        if fuel == 0:
            return False
        _, i, c, wl, wr = cert
        ix, iy = T._div_items(x, wl), T._div_items(xp, wr)
        if ix is None or iy is None:
            return False
        ax, ay = C.aligned(ix, iy)
        return i < len(ax) and check_cert_e(D, q, ysym, lsym, tab, fuel - 1, ax[i], ay[i], c)
    kx, ky = C.skind(x), C.skind(xp)
    if kx is None or ky is None:
        return False
    if tag == 'arity':
        return kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] != ky[1]
    if tag == 'hnfVsDiv':
        return {kx[0], ky[0]} == {'hnf', 'div'}
    if tag == 'engShift':
        return eng_shift_ok_e(D, q, tab, kx, ky)
    if tag == 'hnfArg':
        _, i, c = cert
        return (kx[0] == 'hnf' and ky[0] == 'hnf' and kx[1] == ky[1] and i < kx[1]
                and check_cert_e(D, q, ysym, lsym, tab, fuel, kx[2][i], ky[2][i], c))
    if tag == 'peel':
        if fuel == 0:
            return False
        _, i, c = cert
        if kx[0] != 'div' or ky[0] != 'div':
            return False
        ax, ay = C.aligned(kx[2], ky[2])
        return i < len(ax) and check_cert_e(D, q, ysym, lsym, tab, fuel - 1, ax[i], ay[i], c)
    return False

# ---- the search: Stage 437's search over the table, plus the engine-unfold moves (after the existing moves) ----
def _unfolds_e(D, q, ysym, lsym, tab, x, xp, kx, ky, depth):
    """Stage 437's _unfolds over the table (w_alts_e; every alternative under the extended table)"""
    for tag, k, other in (('unfoldL', kx, xp), ('unfoldR', ky, x)):
        if k is None or k[0] != 'div':
            continue
        wa = w_alts_e(ysym, lsym, tab, k[1])
        if wa is None:
            continue
        e, alts, tab1 = wa
        cs = []
        for alt in alts:
            t = C.unfolded(e, alt, k[2])
            c = (search_e(D, q, ysym, lsym, tab1, t, other, depth - 1) if tag == 'unfoldL'
                 else search_e(D, q, ysym, lsym, tab1, other, t, depth - 1))
            if not c:
                cs = None
                break
            cs.append(c)
        if cs:
            return (tag, cs)
    return None

def _eng_unfolds(D, q, ysym, lsym, tab, x, xp, kx, ky, depth):
    """the engine-unfold moves: unfoldEL then unfoldER, on a side whose sKind head is an ('eng',) atom"""
    for tag, k in (('unfoldEL', kx), ('unfoldER', ky)):
        if k is None or k[0] != 'div':
            continue
        ea = eng_alt(lsym, tab, k[1])
        if ea is None:
            continue
        rnd, tab1 = ea
        t = C.unfolded(len(tab), rnd, k[2])
        c = (search_e(D, q, ysym, lsym, tab1, t, xp, depth - 1) if tag == 'unfoldEL'
             else search_e(D, q, ysym, lsym, tab1, x, t, depth - 1))
        if c:
            return (tag, c)
    return None

SKIND_CAP = 50_000              # entries of the search's sKind memo (cleared when full and per find_cert_e)
FAIL_CAP = 500_000              # entries of the search's failure memo (likewise)
NODE_BUDGET = 500_000           # search_e nodes per find_cert_e call (None: unbounded); the 15 need <= 22,324
_SK, _FAIL, _NODES = {}, {}, [0]
_WIT_ON = [True]                # the witness rules in this pass of find_cert_e (pass 1: off)

class Budget(Exception):
    pass

def _skind(t):
    """C.skind memoised for the search (the checker calls C.skind directly)"""
    k = _SK.get(t, 0)
    if k == 0:
        if len(_SK) >= SKIND_CAP:
            _SK.clear()
        k = _SK[t] = C.skind(t)
    return k

def search_e(D, q, ysym, lsym, tab, x, xp, depth):
    """depth-bounded search for check_cert_e; a certificate or None.  Move order at a node (Stage 441 fix round):
      both sides with sKind: arity / hnfArg (both hnf), hnfVsDiv, engShift, then (depth > 0) peel, unfoldL/R
        (W-atom), unfoldEL/ER (engine atom);
      a side without sKind: the non-witness moves first -- unfoldL/R, unfoldEL/ER on the side that has one -- and
        only then (when _WIT_ON) the template-witness rules ehnfVsDiv, epeel (T.ekind).
    The per-node order alone does not make the search witness-free (i437 293: peel 1 (unfoldEL (peel 1 (epeel ..)))
    is reached before the witness-free peel 1 (unfoldEL (unfoldEL ..)) at the same depth), so find_cert_e runs a
    whole witness-free pass first.  A failure is monotone in depth (every move of depth d is a move of depth d + 1),
    so (tab, x, xp) -> the largest failed depth is memoised (per pass)"""
    key = hash((tuple(tab), x, xp))      # a hash, not the terms: the keys would keep every visited side alive
    if _FAIL.get(key, -1) >= depth:
        return None
    _NODES[0] += 1
    if NODE_BUDGET is not None and _NODES[0] > NODE_BUDGET:
        raise Budget()
    c = _search_e(D, q, ysym, lsym, tab, x, xp, depth)
    if c is None:
        if len(_FAIL) >= FAIL_CAP:
            _FAIL.clear()
        _FAIL[key] = depth
    return c

def _search_e(D, q, ysym, lsym, tab, x, xp, depth):
    kx, ky = _skind(x), _skind(xp)
    if kx is None or ky is None:
        if depth > 0:
            c = (_unfolds_e(D, q, ysym, lsym, tab, x, xp, kx, ky, depth)
                 or _eng_unfolds(D, q, ysym, lsym, tab, x, xp, kx, ky, depth))
            if c:
                return c
        if not _WIT_ON[0]:
            return None
        ex = kx if kx is not None else T.ekind(x, ysym)
        ey = ky if ky is not None else T.ekind(xp, ysym)
        if ex is None or ey is None:
            return None
        if ex[0] == 'hnf' or ey[0] == 'hnf':
            return ('ehnfVsDiv', ex[3] if ex[0] == 'ediv' else ey[3])
        if depth == 0:
            return None
        ax, ay = C.aligned(ex[2], ey[2])
        for i, (a, b) in enumerate(zip(ax, ay)):
            c = search_e(D, q, ysym, lsym, tab, a, b, depth - 1)
            if c:
                return ('epeel', i, c, ex[3] if ex[0] == 'ediv' else None, ey[3] if ey[0] == 'ediv' else None)
        return None
    if kx[0] == 'hnf' and ky[0] == 'hnf':
        if kx[1] != ky[1]:
            return ('arity',)
        for i, (a, b) in enumerate(zip(kx[2], ky[2])):
            c = search_e(D, q, ysym, lsym, tab, a, b, depth)
            if c:
                return ('hnfArg', i, c)
        return None
    if kx[0] == 'hnf' or ky[0] == 'hnf':
        return ('hnfVsDiv',)
    if eng_shift_ok_e(D, q, tab, kx, ky):
        return ('engShift',)
    if depth == 0:
        return None
    ax, ay = C.aligned(kx[2], ky[2])
    for i, (a, b) in enumerate(zip(ax, ay)):
        c = search_e(D, q, ysym, lsym, tab, a, b, depth - 1)
        if c:
            return ('peel', i, c)
    return (_unfolds_e(D, q, ysym, lsym, tab, x, xp, kx, ky, depth)
            or _eng_unfolds(D, q, ysym, lsym, tab, x, xp, kx, ky, depth))

def find_cert_e(D, q, ysym, lsym, tab, x, xp, maxdepth=FUEL_E):
    """two passes of iterative deepening of search_e to maxdepth: first WITHOUT the template-witness rules (so a
    witness-free certificate is found whenever one exists within maxdepth), then -- only when that fails and
    T.WITNESSES is on -- with them.  The certificate is re-checked by check_cert_e at maxdepth; a pass that exhausts
    NODE_BUDGET (each pass has its own) finds nothing (STATS['closedE-budget']); the memos live for one pass"""
    _SK.clear()
    try:
        for wit in ((False, True) if T.WITNESSES[0] else (False,)):
            _WIT_ON[0] = wit
            _FAIL.clear(); _NODES[0] = 0
            try:
                for depth in range(maxdepth + 1):
                    c = search_e(D, q, ysym, lsym, tab, x, xp, depth)
                    if c:
                        if not check_cert_e(D, q, ysym, lsym, tab, maxdepth, x, xp, c):
                            raise AssertionError(f"search_e produced a certificate check_cert_e rejects: {c}")
                        return c
            except Budget:
                T.STATS['closedE-budget'] += 1
            finally:
                T.STATS['closedE-nodes'] += _NODES[0]
        return None
    finally:
        _WIT_ON[0] = True
        _SK.clear(); _FAIL.clear()
