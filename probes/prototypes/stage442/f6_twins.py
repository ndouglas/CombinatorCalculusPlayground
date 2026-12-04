# f6: extensional twins in pure S: distinct normal forms y != y' with nf(y v1..vk) == nf(y' v1..vk) (k = 1, 2).
import sys, collections
sys.setrecursionlimit(10000)
N = int(sys.argv[1]); STEPS = 300; SIZE = 3000
def A(f, x): return (f, x)
def size(t):
    st=[t]; n=0
    while st:
        x=st.pop(); n+=1
        if n > SIZE: return n
        if isinstance(x, tuple): st.append(x[0]); st.append(x[1])
    return n
def step(t):
    """leftmost-outermost one step, None if normal"""
    # spine
    args = []; h = t
    while isinstance(h, tuple): args.append(h[1]); h = h[0]
    args.reverse()
    if h == 'S' and len(args) >= 3:
        x, y, z = args[:3]
        r = A(A(x, z), A(y, z))
        for a in args[3:]: r = A(r, a)
        return r
    for i, a in enumerate(args):
        s = step(a)
        if s is not None:
            r = h
            for j, b in enumerate(args): r = A(r, s if j == i else b)
            return r
    return None
def nf(t):
    for _ in range(STEPS):
        s = step(t)
        if s is None: return t
        t = s
        if size(t) > SIZE: return None
    return None
def terms(n, memo={}):
    if n in memo: return memo[n]
    out = ['S'] if n == 1 else [A(f, x) for k in range(1, n) for f in terms(k) for x in terms(n - k)]
    memo[n] = out; return out
def show(t):
    if not isinstance(t, tuple): return t
    f, x = t
    return f"{show(f)} {show(x) if not isinstance(x, tuple) else '(' + show(x) + ')'}"
for k in (1,):
    groups = collections.defaultdict(list); tot = 0; nonnorm = 0
    for n in range(1, N + 1):
        for y in terms(n):
            if step(y) is not None: continue   # y must be a normal form
            tot += 1
            t = y
            for i in range(k): t = A(t, f'v{i}')
            r = nf(t)
            if r is None: nonnorm += 1; continue
            groups[r].append(y)
    tw = [g for g in groups.values() if len(g) > 1]
    print(f"arity {k}: {tot} normal forms <= {N} leaves, {nonnorm} with no nf found for y v..; twin classes {len(tw)}, members {sum(len(g) for g in tw)}")
    for g in sorted(tw, key=lambda g: size(g[0]))[:8]:
        print("   ", " | ".join(show(y) for y in g[:4]))
