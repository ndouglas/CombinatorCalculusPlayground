import os, sys, time
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage416_hc as H
from stage417_decreasing import parse
Y1 = 'S (S (S S) S) (S S S)'; Y2 = 'S (S S (S S S)) (S (S S S) S)'
pairs = [l.strip() for l in sys.argv[2:]]
BUD = int(sys.argv[1])
H.freeze()
for p in pairs:
    H.reset()
    a = parse(p.replace('Y', '(' + Y1 + ')')); b = parse(p.replace('Y', '(' + Y2 + ')'))
    t0 = time.time()
    try:
        r = H.lazy_compare(a, b, BUD)
        c = H.conv(a, b, 48, 8)
    except H.BudgetExceeded as e:
        r, c = ('budget', str(e)), '-'
    print(p, '| lazy', r, '| conv', c, f'{time.time()-t0:.1f}s', flush=True)
