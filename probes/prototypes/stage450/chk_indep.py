# second, independent checker (v12 check.py logic; recomputes the common-term relation itself, ignores cert.reach)
import sys, json
sys.setrecursionlimit(100000)
def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split(); pos = 0
    def seq():
        nonlocal pos; t = None
        while pos < len(toks) and toks[pos] != ')':
            tk = toks[pos]; pos += 1
            if tk == '(':
                x = seq(); pos += 1
            else:
                assert tk == 'S'; x = 'S'
            t = x if t is None else (t, x)
        return t
    return seq()
rows = [[x.strip() for x in l.split('|')] for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
good = bad = 0
for l in open(sys.argv[2]):
    r = json.loads(l)
    if 'cert' not in r: continue
    c = r['cert']; SV = c['sv']; D = {}
    for a, b, x in c['trans']: D.setdefault((a, b), set()).add(x)
    memo = {}
    def run(t):
        if t == 'S': return {SV}
        k = id(t)
        if k in memo: return memo[k][1]
        A = run(t[0]); B = run(t[1]); out = set()
        for x in A:
            for y in B: out |= D.get((x, y), set())
        memo[k] = (t, out); return out
    t, u = parse(rows[r['i']][0]), parse(rows[r['i']][1])
    ok = c['q1'] in run(t)
    memo.clear(); ok = ok and c['q2'] in run(u)
    byres = {}
    for (p, q), rs in D.items():
        for x in rs: byres.setdefault(x, []).append((p, q))
    for q, ins in byres.items():
        for (p1, qz) in ins:
            for (p2, qy) in byres.get(p1, []):
                for (p3, qx) in byres.get(p2, []):
                    if p3 != SV: continue
                    if not any(q in D.get((a, b), ()) for a in D.get((qx, qz), ()) for b in D.get((qy, qz), ())): ok = False
    reach = {(SV, SV)}; ch = True
    while ch:
        ch = False; lst = list(reach)
        for (a, a2) in lst:
            for (b, b2) in lst:
                for x in D.get((a, b), ()):
                    for x2 in D.get((a2, b2), ()):
                        if (x, x2) not in reach: reach.add((x, x2)); ch = True
    ok = ok and (c['q1'], c['q2']) not in reach
    good += ok; bad += (not ok)
print(sys.argv[2], 'independent check: ok', good, 'fail', bad)
