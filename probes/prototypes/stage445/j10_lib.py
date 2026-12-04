# j10: the C32-deep canonical peel path, recording the level nodes u_l and items c_l (hash-consed, one Store per run)
import sys
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage444_deep as D
from stage444_deep import Store, run, absorbed, first_item, settle, measures, at, replace_at, Budget, Y, S, NATOMS

SP = '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad'


def terms_all():
    T = {}
    for kind, f in (('h8', 'h8_nohnf11.tsv'), ('rnd', 'i9_rnd14.tsv'), ('a3', 'a3_terms.txt')):
        for tid, t in D.load(kind, SP + '/' + f): T[tid] = t
    return T


def trace_nodes(t, pos, levels=40, nodes=200_000):
    """as D.deep_trace, but returns (st, out) with out['U'] = [u_1..], out['C'] = [c_1..], out['K'] = next kinds"""
    st = Store(nodes)
    out = dict(outcome=None, levels=0, why=None, U=[], C=[], K=[], M=[], hold=[])
    with D._deep():
        term = st.parse(t)
        sub = at(st, term, pos)
        node = replace_at(st, term, pos, Y)
        out['y'] = sub
        try:
            res = run(st, node, sub)
            level = 1; path = []
            while True:
                out['U'].append(node); out['levels'] = level
                if absorbed(res):
                    out.update(outcome='absorbed', why='run'); break
                it = first_item(res)
                if it is None or it[0] == 'late':
                    out.update(outcome='budget', why='held' if it is None else 'late'); break
                _, kc, i, c = it
                out['C'].append(c); out['hold'].append((kc + 1, i)); out['M'].append(measures(st, c))
                ctx = dict(runs=0, steps=0)
                o = settle(st, c, sub, ctx)
                if o[0] == 'nf':
                    out.update(outcome='nf', shape=o[1], peel=o[2]); break
                if o[0] == 'absorbed':
                    out.update(outcome='absorbed', why='item'); break
                if o[0] == 'budget':
                    out.update(outcome='budget', why=o[1]); break
                _, nxt, res = o
                out['K'].append('I' if nxt == c else 'H')
                path.append(node)
                if nxt in path:
                    out.update(outcome='budget', why='cycle', cycle=len(path) - path.index(nxt)); break
                if level >= levels:
                    out.update(outcome='budget', why='levels'); break
                level += 1; node = nxt
        except Budget as e:
            out.update(outcome='budget', why=str(e))
    return st, out
