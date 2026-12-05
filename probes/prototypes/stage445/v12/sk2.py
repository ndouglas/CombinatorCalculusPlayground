from sk import *
def twinN(a):
    W = A(A(a, A(S, a)), A(A(S, a), A(S, a)))
    return A(A(a, W), A(A(a, W), A(A(S, a), W)))
def is_dredex(t):
    return (not isinstance(t, str)) and t[0] == 'Y'
def reductsD(t):
    """one-step reducts under S-rule + delta (Y a -> twinN a), any position; list of (kind, term)"""
    out = []
    if isinstance(t, str): return out
    if is_redex(t): out.append(contract(t))
    if is_dredex(t): out.append(twinN(t[1]))
    f, a = t
    for f2 in reductsD(f): out.append(A(f2, a))
    for a2 in reductsD(a): out.append(A(f, a2))
    return out
def head_stepD(t):
    h, args = spine(t)
    if h == 'S' and len(args) >= 3:
        x, y, z = args[:3]
        return mk(A(A(x, z), A(y, z)), args[3:])
    if h == 'Y' and len(args) >= 1:
        return mk(twinN(args[0]), args[1:])
    return None
