# c3: shared helpers for the rank-3 spike (scratch; imports the (A3) scratch prototypes read-only).
import sys, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a3_pt as PT
from a3_lib import show_sym
C, T, DS = PT.C, PT.T, PT.DS
TERMS = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'a3_terms.txt'))]

def build_Ts(term, builder=None):
    builder = builder or PT.build
    w = DS.LK.window(term)
    if w is None:
        return None, 'trace'
    st, cores = w
    try:
        out = DS.skeletons(st, cores)
    except DS.Big:
        return None, 'big'
    Ts, rowsets = [], []
    for sk, rows in out.items():
        Tm = builder(sk, rows)
        if Tm is None:
            return None, 'low-height'
        if T.tsize(Tm[0]) > DS.SKEL_CAP:
            return None, 'big'
        if Tm not in Ts:
            Ts.append(Tm); rowsets.append(rows)
    return (Ts, rowsets), None

def sh(t, n=300):
    """capped rendering (never materialises an exponential tree)"""
    out = []; budget = [n]
    def go(u, paren):
        if budget[0] <= 0:
            return
        if not isinstance(u, tuple):
            out.append(u); budget[0] -= len(u); return
        if paren:
            out.append('('); budget[0] -= 1
        go(u[1], False); out.append(' '); budget[0] -= 1
        go(u[2], isinstance(u[2], tuple))
        if paren:
            out.append(')'); budget[0] -= 1
    go(t, False)
    s = ''.join(out)
    return s if budget[0] > 0 else s[:n] + '...'

def tsize(t, memo=None):
    """tree size (DAG-memoised by id)"""
    memo = {} if memo is None else memo
    if not isinstance(t, tuple):
        return 1
    r = memo.get(id(t))
    if r is None:
        r = memo[id(t)] = 1 + tsize(t[1], memo) + tsize(t[2], memo)
    return r
