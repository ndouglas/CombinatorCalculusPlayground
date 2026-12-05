import json, sys, collections
for f in sys.argv[1:]:
    c = collections.Counter(); lv = collections.Counter(); sz = []; fails = []; bugs = []
    for l in open(f):
        r = json.loads(l); c[r['verdict']] += 1
        if r['verdict'] == 'SEP': lv[r['level']] += 1; sz.append(tuple(r['size']) if r['size'] else None)
        elif r['verdict'] == 'FAIL': fails.append(r)
        else: bugs.append(r)
    print(f, dict(c), dict(lv))
    st = sorted(s for s in sz if s)
    if st: print('   SEP states min/median/max', st[0][0], st[len(st)//2][0], max(s[0] for s in st), ' trans max', max(s[1] for s in st))
    for r in bugs: print('   BUG', r['i'], r['t1'], '|', r['t2'])
