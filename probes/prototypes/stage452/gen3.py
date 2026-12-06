# Q19 scratch, census 3 ("deep difference"): E x_n vs E y_n with distinct NFs x_n, y_n that agree except at depth n
# (S vs S S). Certificates as census 2 (joinable_app_iff_of_noHnf + NoHnf E + distinct NFs, composed on paper).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import P, S, SS, app, show, F, cSF, saw2F, tw1, X, C0, T

def R(n, x):                       # right-nested S (S (... x))
    for _ in range(n):
        x = app(S, x)
    return x

HEADS = [('F00·S', app(F(0, 0), S), 'noHnf_F_apps'), ('cSF00', cSF(0, 0), 'noHnf_cSF'),
         ('saw2F00·tw1', saw2F(0, 0, tw1), 'saw2F_noHnf twinR1'), ('X1(S)', X(1, S), 'eKind_sound(twinX1)'),
         ('cand1', C0(tw1), 'twin_ctx_noHnf')]
PAIRS = ([('T%d' % n, T(n, S), T(n, SS)) for n in range(1, 7)]
         + [('R%d' % n, R(n, S), R(n, SS)) for n in range(1, 7)])

def main(outp):
    with open(outp, 'w') as f:
        for hn, E, lem in HEADS:
            for pn, x, y in PAIRS:
                assert P.is_nf(x) and P.is_nf(y) and x != y
                f.write('%s | %s | D-deep:%s;%s:%s\n' % (show(app(E, x)), show(app(E, y)), hn, pn, lem))
    print(len(HEADS) * len(PAIRS), 'rows')

if __name__ == '__main__':
    main(sys.argv[1])
