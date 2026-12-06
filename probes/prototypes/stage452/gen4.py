# Q19 scratch, census 4 ("engine recurrence"): saw2E y (saw2St s0 n) vs saw2E y (saw2St s0 (n + p)), p >= 1.
# Non-convertible by Theorem S' (Sawtooth2.saw2_no_recurrence hR hS, generic in s0, n, p) for every y below that has
# kernel Layer2Round / Layer2Slots instances (yNNR / yNNS in Sawtooth2Y.lean; holdRound / holdSlots for holdY).
# Both sides NoHnf (saw2F_noHnf hR). The y strings are read from the doc comments of Sawtooth2Y.lean and re-checked
# against the Lean `def` by a structural parse of its app/S syntax.
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import P, S, app, show, saw2F

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..',
                    'CombinatorCalculusPlayground', 'Universality', 'Sawtooth2Y.lean')

def lean_term(s):
    """parse Lean `app (app S S) S`-syntax into a stage447 term"""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0
    def atom():
        nonlocal pos
        tk = toks[pos]; pos += 1
        if tk == 'S':
            return S
        if tk == '(':
            x = expr(); assert toks[pos] == ')'; pos += 1
            return x
        raise ValueError(tk)
    def expr():
        nonlocal pos
        if toks[pos] == 'app':
            pos += 1
            f = atom(); a = atom()
            return (f, a)
        return atom()
    t = expr(); assert pos == len(toks)
    return t

def ys(src):
    out = {}
    for m in re.finditer(r'^def (y\d+) : Term := (.*)$', src, re.M):
        out[m.group(1)] = lean_term(m.group(2))
    return out

def st_next(s):
    j, b = s
    return (j - 1, b) if j > 0 else (b + 1, b + 1)

def st(s0, n):
    for _ in range(n):
        s0 = st_next(s0)
    return s0

def saw2E(y, s):
    return saw2F(s[0] + 1, s[1], y)

def main(outp):
    src = open(LEAN).read()
    Y = ys(src)
    names = [n for n in ('y29', 'y30', 'y31', 'y00', 'y32', 'y01') if n in Y and re.search(r'\b%sS\b' % n, src)]
    Y['holdY'] = P.parse('S (S (S (S S))) S')        # Sawtooth2.holdY = app (app S (app S (app S (app S S)))) S
    names.append('holdY')
    rows = 0
    with open(outp, 'w') as f:
        for yn in names:
            y = Y[yn]
            for n in range(0, 5):
                for p in (1, 2, 3):
                    a, b = st((1, 1), n), st((1, 1), n + p)
                    f.write('%s | %s | K-recur:%s;s0=(1,1);n=%d;p=%d;%s~%s:saw2_no_recurrence\n'
                            % (show(saw2E(y, a)), show(saw2E(y, b)), yn, n, p, a, b))
                    rows += 1
    print(names, rows, 'rows')

if __name__ == '__main__':
    main(sys.argv[1])
