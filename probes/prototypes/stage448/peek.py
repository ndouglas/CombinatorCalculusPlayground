import sys
from lock import *
def show(ctx, n):
    if n == 0: return 'S'
    f, a = ctx.kids[n]
    sa = show(ctx, a)
    return show(ctx, f) + ' ' + (sa if a == 0 else '(' + sa + ')')
nl = int(sys.argv[1]); which = int(sys.argv[2]); H = int(sys.argv[3])
cnt = 0
for t in gen(nl):
    ctx = Ctx(); n = ctx.intern(t)
    args = ctx.spine(n); steps = 0
    while len(args) >= 3 and steps < 400 and sum(ctx.sz[a] for a in args) < 20000:
        x, y, z = args[:3]; args = ctx.spine(x) + [z, ctx.mk(y, z)] + args[3:]; steps += 1
    if len(args) >= 3:
        if cnt == which:
            ctx = Ctx(); n = ctx.intern(t); args = ctx.spine(n)
            print(show(ctx, n))
            for s in range(H):
                print(s, len(args), [ctx.sz[a] for a in args][:12], (' | '.join(show(ctx, a) for a in args))[:220])
                x, y, z = args[:3]; args = ctx.spine(x) + [z, ctx.mk(y, z)] + args[3:]
            break
        cnt += 1
