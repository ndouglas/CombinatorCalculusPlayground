# Independent common-reduct witness in stage447_sep's own term representation; replayed with stage447_sep.replay.
import sys, json
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
sys.setrecursionlimit(100000)
from stage447_sep import parse, show, size, replay, head_normalise, step_at
W1, W2, W3 = parse('S S (S S) S'), parse('S S S S S'), parse('S S (S S S)')
def wsub(t, p, steps):
    if t == W1: steps.append(p); return W3
    if t == W2: steps.append(p + 'L'); steps.append(p); return W3
    if t == 'S': return t
    f = wsub(t[0], p + 'L', steps); a = wsub(t[1], p + 'R', steps)
    return (f, a)
def norm(t, p, steps, d):
    h, hs = head_normalise(t, 300, 200000)
    if h is None or d == 0:
        return wsub(t, p, steps)
    steps.extend(p + q for q in hs)
    if h == 'S': return h
    if h[0] == 'S':
        return ('S', norm(h[1], p + 'R', steps, d - 1))
    return (('S', norm(h[0][1], p + 'LR', steps, d - 1)), norm(h[1], p + 'R', steps, d - 1))
out = []
for i, l in enumerate(open('pairs17.txt')):
    s1, s2 = l.strip().split(' | ')
    t, u = parse(s1), parse(s2)
    st, su = [], []
    nt = norm(t, '', st, 40); nu = norm(u, '', su, 40)
    rt, ru = replay(t, st), replay(u, su)
    ok = rt == ru == nt == nu
    print(i, 'JOINED' if ok else 'not joined', 'steps', len(st), len(su), 'common reduct size', size(rt))
    out.append({'t': s1, 'u': s2, 'steps_t': st, 'steps_u': su, 'common': show(rt), 'joined': ok})
json.dump(out, open('witness17.json', 'w'))
