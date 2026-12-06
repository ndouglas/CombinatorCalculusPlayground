# Q19 scratch, census 2 ("native-NF peel"): E x vs E y, E a kernel-NoHnf head, x != y normal forms <= 4 leaves.
# Non-convertible by joinable_app_iff_of_noHnf (InfSpine) + NoHnf E (lemma named per head) + distinct NFs
# (joinable_iff_nf_eq / confluence); composed on paper. Both sides have no hnf (NoHnf E => NoHnf (E x)).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen
from gen import P, S, SS, app, show, F, cSF, saw2F, tw1, tw2, X, C0

def nfs(maxleaves):
    by = {1: [S]}
    for n in range(2, maxleaves + 1):
        by[n] = [app(a, b) for k in range(1, n) for a in by[k] for b in by[n - k] if P.is_nf(app(a, b))]
    return [t for n in sorted(by) for t in by[n]]

HEADS = ([('F%d%d·%s' % (j, b, rn), app(F(j, b), r), 'noHnf_F_apps') for j in range(3) for b in range(3)
          for rn, r in (('S', S), ('SS', SS))]
         + [('cSF%d%d' % (j, b), cSF(j, b), 'noHnf_cSF') for j in range(2) for b in range(2)]
         + [('saw2F%d%d·tw1' % (j, b), saw2F(j, b, tw1), 'saw2F_noHnf twinR1') for j in range(2) for b in range(2)]
         + [('X1(S)', X(1, S), 'eKind_sound(twinX1)'), ('X1(SS)', X(1, SS), 'eKind_sound(twinX1)'),
            ('cand1', C0(tw1), 'twin_ctx_noHnf')])

def main(outp):
    N = nfs(4)
    assert len(N) == len(set(N)) and all(P.is_nf(x) for x in N)
    n = 0
    with open(outp, 'w') as f:
        for hn, E, lem in HEADS:
            for i, x in enumerate(N):
                for y in N[i + 1:]:
                    f.write('%s | %s | N-peel:%s;%s~%s:%s\n' % (show(app(E, x)), show(app(E, y)), hn,
                                                                show(x).replace(' ', '_'), show(y).replace(' ', '_'), lem))
                    n += 1
    print(len(N), 'NFs', len(HEADS), 'heads', n, 'rows')

if __name__ == '__main__':
    main(sys.argv[1])
