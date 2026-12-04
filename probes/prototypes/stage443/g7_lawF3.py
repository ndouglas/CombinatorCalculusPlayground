# g7: law check for P2/P4: F(j,b,y) exposed at L0^(b+1+[j==0]).L1.L<s>.H0 ; usage g7_lawF3.py PAIR slot
import sys, time
import g7_hc as H, g7_lib as G
exec(open('g7_engines.py').read().split("H.freeze()")[0].replace("pair = sys.argv[1]; B2 = int(sys.argv[2]) if len(sys.argv) > 2 else 100_000", "pair = sys.argv[1]"))
H.freeze(); s = int(sys.argv[2])
for j in range(0, 4):
    for b in range(0, 5):
        H.reset()
        sym = saw2F(j, b, Y)
        k = b + 1 + (j == 0)
        path = '.'.join(['L0'] * k + ['L1', 'L%d' % s, 'H0'])
        try: rr = G.real_follow(H.subst(sym, Y, parse(y1s)), H.subst(sym, Y, parse(y2s)), path)
        except H.BudgetExceeded: rr = 'budget'
        print(pair, f'F({j},{b},y)', 'depth', k + 3, path, rr, flush=True)
