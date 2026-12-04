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
# Usage: imported by probes/stage437_templates.py (route closedE) and probes/test_stage441_unfold.py.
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
