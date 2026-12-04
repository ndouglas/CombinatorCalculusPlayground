# merge: base run (all terms) with the deep-cascade rerun of the d3>0 terms; print the counts table
import json, sys, collections
base = {json.loads(l)['i']: json.loads(l) for l in open(sys.argv[1])}
if len(sys.argv) > 2:
    for l in open(sys.argv[2]):
        r = json.loads(l); base[r['i']] = r
R = list(base.values())
st = collections.Counter(r['status'] for r in R)
print('terms', len(R), dict(st), 'by leaves', sorted(collections.Counter(r['leaves'] for r in R).items()))
ok = [r for r in R if r['status'] == 'ok']
tot = lambda k: sum(r.get(k, 0) or 0 for r in ok)
c = tot('cand'); f0 = tot('f0')
print('reducts (head states t_0..t_400)', sum(r['walk'] + 1 for r in ok), 'walk<400:', sum(1 for r in ok if r['walk'] < 400))
print('candidate pairs (u, t)', c)
print('after F0 spine>=3', f0, f'{100*(c-f0)/c:.2f}% killed')
prev = f0
for k in ['d1', 'd2', 'd3', 'd4', 'd5', 'd6', 'lazy', 'joins']:
    v = tot(k)
    print(f'after {k}', v, f'killed {prev - v} = {100*(prev-v)/prev:.3f}% of previous' if prev else '')
    prev = v
print('terms with dk>0:', {k: sum(1 for r in ok if r.get(k)) for k in ['d2', 'd3', 'd4', 'd5', 'd6']})
print('capped', tot('capped'), 'short_horizon', tot('short_horizon'), 'literal_state_hits', tot('literal_state_hits'), 'sanity_fail', tot('sanity_fail'))
print('max tree leaves in walk', max(r['maxleaves'] for r in ok), 'median', sorted(r['maxleaves'] for r in ok)[len(ok)//2])
print('time s', round(sum(r['sec'] for r in R)), 'mean per term', round(sum(r['sec'] for r in R)/len(R), 3))
for r in R:
    if r['status'] != 'ok': print('  SKIP', r['i'], r['t'], r['status'], r.get('d3'))
    for s in r.get('survivors', []): print('  SURV', r['i'], r['t'], s['uleaves'], s['depth'], s['lazy'], s['join'])
