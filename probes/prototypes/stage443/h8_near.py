import sys, collections
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import h8_lib2 as G, stage416_hc as H
N = 11; i = int(sys.argv[1]); D = int(sys.argv[2])
allt = [t for n in range(1, N + 1) for t in H.terms(n)]; H.freeze()
t = allt[i]; G.reset_term()
states = G.head_seq(t, 400, 120_000)
G.mark_level1()
prefix_of = {}
for k, s in enumerate(states):
    x = s; m = 0
    while x != H.S:
        prefix_of.setdefault(x, (k, m)); x = H.L[x]; m += 1
U0 = sorted(u for u in G.subterms_of(states) if len(H.spine(u)) >= 3)
near = []
for u in U0:
    try:
        if all(G.agree(u, t, d) for d in range(1, D + 1)): near.append(u)
    except G.Cap: pass
    G.rollback()
def path(x, y, d):
    """a path to a depth-d disagreement"""
    out = []
    while d > 0 and x != y:
        kx, ky = G.kind(x), G.kind(y)
        tag = (G.kindtag(kx), G.kindtag(ky))
        if tag[0] != tag[1] or (kx[0] == 'H' and G.is_nf(x) and G.is_nf(y)):
            out.append(('DIFF', tag, H.show(x)[:60], H.show(y)[:60])); return out
        for j, (a, b) in enumerate(zip(kx[1], ky[1])):
            if not G.agree(a, b, d - 1):
                out.append((tag[0], j)); x, y, d = a, b, d - 1; break
        else:
            return out + ['?']
    return out
print('term', H.show(t), 'candidates', len(U0), f'agree to depth {D}:', len(near))
print('engine prefixes among them:', sum(1 for u in near if u in prefix_of), 'size hist', collections.Counter(H.LV[u] for u in near).most_common(6))
for u in near[:: max(1, len(near) // 4)][:4]:
    print('---', H.LV[u], 'prefix-of-state', prefix_of.get(u), 'agree_depth', G.agree_depth(u, t, 9))
    print('   u =', H.show(u)[:200])
    print('   path to difference:', path(u, t, G.agree_depth(u, t, 9) + 1))
    G.rollback(force=True)
