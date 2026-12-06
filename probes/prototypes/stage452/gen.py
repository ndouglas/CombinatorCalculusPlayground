# Q19 scratch: H2 pairs whose NON-convertibility follows from kernel-checked Lean theorems (not from DESC-GF).
# Each row: t | u | family:params:cert   (stage447_sep set format). The certificate column names the Lean theorem(s);
# 'comp' = kernel lemmas composed on paper (each lemma kernel-checked, the composition not formalised).
# Python <-> Lean term identity is by construction (same definitions; see defs below and the Lean file cited).
import os, sys
sys.path.insert(0, os.environ.get('PROBES') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
import stage447_sep as P

S = 'S'
app, show, parse = P.app, P.show, P.parse
SS = app(S, S)
c = app(S, SS, SS)                                   # SClass.c = saw2c = S (S S) (S S)
def T(n, x):
    for _ in range(n):
        x = app(SS, x)
    return x
def F(j, b):                                         # SClass.F j b = T_j c (T_{b+1} c) S
    return app(T(j, c), T(b + 1, c), S)
def saw2F(j, b, y):                                  # Sawtooth2.saw2F
    return app(T(j, c), T(b + 1, c), y)
def cSF(j, b):                                       # SClass: NoHnf (c S (F j b))  [noHnf_cSF]
    return app(c, S, F(j, b))
tw1 = parse('S (S (S S) S) (S S S)')                 # Twins.twin1
tw2 = parse('S (S S (S S S)) (S (S S S) S)')         # Twins.twin2
def X(i, Z):                                         # TwinSep: twin_i (S S twin_i) Z
    tw = tw1 if i == 1 else tw2
    return app(tw, app(SS, tw), Z)
def C0(h):                                           # TreeAut.C0 = S S S (S (S (S []))) (S (S S))
    return app(S, S, S, app(S, app(S, app(S, h))), app(S, SS))

ZPOOL = [('S', S), ('SS', SS), ('SSS', app(S, S, S)), ('S(SS)', app(S, SS)), ('tw1', tw1), ('tw2', tw2),
         ('cSF00', cSF(0, 0)), ('blow', parse('S (S (S S S) (S S)) S'))]
APOOL = [('S', S), ('SS', SS), ('tw1', tw1), ('cSF00', cSF(0, 0))]
# distinct-NF pairs (non-joinable by confluence: joinable_iff_nf_eq); checked NF and distinct below
NFPAIRS = [('tw', tw1, tw2), ('S~SS', S, SS), ('SSS~S(SS)', app(S, S, S), app(S, SS)),
           ('SS~S(SS)', SS, app(S, SS))]

def rows():
    out = []
    # A: expose_not_joinable (TwinSep, all K-free Z1, Z2): X1(Z1) !~ X2(Z2)
    for n1, z1 in ZPOOL:
        for n2, z2 in ZPOOL:
            out.append((X(1, z1), X(2, z2), 'A-expose:%s,%s:expose_not_joinable' % (n1, n2)))
    # B: equal-length applications of the exposure pair (comp: expose_not_joinable, NoHnf of X_i via eKind_sound,
    #    joinable_apps_of_noHnf)
    for n, z in ZPOOL[:4] + ZPOOL[6:7]:
        for na, a in APOOL:
            for nb, b in APOOL:
                if (na, nb) in (('S', 'S'), ('tw1', 'S'), ('cSF00', 'cSF00'), ('S', 'tw1')):
                    out.append((app(X(1, z), a), app(X(2, z), b), 'B-expose-app:%s;%s,%s:comp' % (n, na, nb)))
        out.append((app(X(1, z), S, SS), app(X(2, z), SS, S), 'B-expose-app2:%s;S SS,SS S:comp' % n))
    # C: saw2F_twin_sep (all j, b)
    for j in range(4):
        for b in range(5):
            out.append((saw2F(j, b, tw1), saw2F(j, b, tw2), 'C-saw2F:%d,%d:saw2F_twin_sep' % (j, b)))
    #    equal-length applications (comp: saw2F_twin_sep, saw2F_noHnf twinR_i, joinable_apps_of_noHnf)
    for j, b in ((0, 1), (1, 1), (2, 2)):
        for na, a in APOOL:
            out.append((app(saw2F(j, b, tw1), a), app(saw2F(j, b, tw2), a), 'C-saw2F-app:%d,%d;%s:comp' % (j, b, na)))
    # D: candidate 1 = TreeAut.t1 / t2 (twin_ctx_not_joinable) and equal-length applications
    #    (comp: twin_ctx_noHnf, joinable_apps_of_noHnf)
    out.append((C0(tw1), C0(tw2), 'D-cand1::twin_ctx_not_joinable'))
    for na, a in APOOL:
        for nb, b in APOOL:
            out.append((app(C0(tw1), a), app(C0(tw2), b), 'D-cand1-app:%s,%s:comp' % (na, nb)))
    # E: peeling under SClass F-heads: (F j b r) x !~ (F j' b' r') y whenever x !~ y
    #    (comp: noHnf_F_apps, joinable_app_iff_of_noHnf; x !~ y by distinct NFs or by a kernel H2 pair)
    inner = [(n, x, y, 'nf') for n, x, y in NFPAIRS] + [('X(S)', X(1, S), X(2, S), 'expose'),
                                                       ('cand1', C0(tw1), C0(tw2), 'twin_ctx')]
    for (j, b, j2, b2) in ((0, 0, 0, 0), (0, 1, 0, 1), (1, 2, 1, 2), (0, 1, 2, 0)):
        for nr, r in (('S', S), ('tw1', tw1), ('cSF00', cSF(0, 0))):
            for n, x, y, why in inner:
                out.append((app(F(j, b), r, x), app(F(j2, b2), r, y),
                            'E-Fpeel:%d,%d/%d,%d;%s;%s:comp-%s' % (j, b, j2, b2, nr, n, why)))
            # the difference duplicated into the r slot too: (F j b x) x vs (F j b y) y
        for n, x, y, why in inner:
            out.append((app(F(j, b), x, x), app(F(j2, b2), y, y),
                        'E-Fpeel-dup:%d,%d/%d,%d;%s:comp-%s' % (j, b, j2, b2, n, why)))
    # F: a non-last position under c S (F j b) (comp: noHnf_cSF, NoHnf.apps, joinable_apps_of_noHnf)
    for (j, b) in ((0, 0), (1, 1)):
        for n, x, y, why in inner:
            for na, a in APOOL[:3]:
                out.append((app(cSF(j, b), x, a), app(cSF(j, b), y, a), 'F-cSF-mid:%d,%d;%s;%s:comp-%s' % (j, b, n, na, why)))
    # G: nested peels: H (H x) vs H (H y), H = F 0 1 S  (comp, twice)
    H = app(F(0, 1), S)
    for n, x, y, why in inner:
        out.append((app(H, app(H, x)), app(H, app(H, y)), 'G-nest2:%s:comp-%s' % (n, why)))
        out.append((app(H, app(cSF(0, 0), app(H, x))), app(H, app(cSF(0, 0), app(H, y))), 'G-nest3:%s:comp-%s' % (n, why)))
    return out

def main(outp):
    for n, x, y in NFPAIRS:
        assert P.is_nf(x) and P.is_nf(y) and x != y, n
    rs = rows()
    seen = set()
    with open(outp, 'w') as f:
        for t, u, lab in rs:
            k = (show(t), show(u))
            if k in seen or t == u:
                continue
            seen.add(k)
            f.write('%s | %s | %s\n' % (k[0], k[1], lab))
    print(len(seen), 'rows')

if __name__ == '__main__':
    main(sys.argv[1])
