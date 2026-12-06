# Q19 scratch, census 5 ("hard inner"): H x vs H y, H a kernel-NoHnf head, x !~ y a kernel pair:
#   bump (SClass.bump_not_joinable j b a p: T_{a+p} c S (F j b) !~ T_a c S (F j b)), cand1 (twin_ctx_not_joinable),
#   X(S) (expose_not_joinable). Composition: joinable_app_iff_of_noHnf + NoHnf H (lemma per head), on paper.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import P, S, SS, app, show, F, cSF, tw1, tw2, X, C0, T, c

HEADS = [('F00·S', app(F(0, 0), S), 'noHnf_F_apps'), ('F01·S', app(F(0, 1), S), 'noHnf_F_apps'),
         ('F00·SS', app(F(0, 0), SS), 'noHnf_F_apps'), ('cSF00', cSF(0, 0), 'noHnf_cSF'),
         ('X1(S)', X(1, S), 'eKind_sound(twinX1)'), ('cand1', C0(tw1), 'twin_ctx_noHnf')]
INNER = ([('bump%d%d;a=%d;p=%d' % (j, b, a, p), app(T(a + p, c), S, F(j, b)), app(T(a, c), S, F(j, b)),
           'bump_not_joinable') for j in range(2) for b in range(2) for a in range(2) for p in (1, 2)]
         + [('cand1', C0(tw1), C0(tw2), 'twin_ctx_not_joinable'), ('X(S)', X(1, S), X(2, S), 'expose_not_joinable')])

def main(outp):
    n = 0
    with open(outp, 'w') as f:
        for hn, H, lem in HEADS:
            for inn, x, y, il in INNER:
                f.write('%s | %s | I-inner:%s;%s:%s+%s\n' % (show(app(H, x)), show(app(H, y)), hn, inn, lem, il))
                n += 1
    print(n, 'rows')

if __name__ == '__main__':
    main(sys.argv[1])
