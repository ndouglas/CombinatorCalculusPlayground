import sys, time
sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')
import stage447_sep as SP
rows = [l.split(' | ') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
for i, (a, b, lab) in enumerate(rows):
    t, u = SP.parse(a), SP.parse(b)
    log = []
    t0 = time.time()
    c = SP.separate(t, u, log=log)
    ok = c is not None and SP.check(c, t, u)
    print(i, lab.split()[3], 'SEP' if c else 'no', c.level if c else '', c.nstates if c else '', ok, '%.1f' % (time.time()-t0), [x[:2] for x in log][-4:], flush=True)
