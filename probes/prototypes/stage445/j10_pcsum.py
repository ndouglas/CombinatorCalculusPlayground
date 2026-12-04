import json, sys
from collections import Counter
R = [json.loads(l) for l in open(sys.argv[1])]
CK = ['100', '250', '500', '1000', '1500', '2000', '2500']
for s in sorted({r['set'] for r in R}):
    G = [r for r in R if r['set'] == s and r.get('stop') == 'cap' and r.get('ck')]
    # exposed in-window: some carrying permanent entry at the last checkpoint
    E = [r for r in G if r['ck'][CK[-1]]['perm_carry'] > 0]
    print('== set', s, 'runs', len(G), 'with a carrying permanent item by step 2500 (Exposed in window):', len(E))
    held = [r for r in E if all(r['ck'][k]['op_ua'] > 0 for k in CK)]
    print('  operator UA copies > 0 at every checkpoint 100..2500:', len(held), '(%.1f%%)' % (100 * len(held) / max(1, len(E))))
    heldl = [r for r in E if all(r['ck'][k]['op_live'] > 0 for k in CK)]
    print('  operator LIVE copies > 0 at every checkpoint:', len(heldl))
    zero = Counter(next((k for k in CK if r['ck'][k]['op_ua'] == 0), None) for r in E)
    print('  first checkpoint with operator UA = 0:', dict(zero))
    back = [r for r in E if any(r['ck'][a]['op_ua'] == 0 and r['ck'][b]['op_ua'] > 0 for a, b in zip(CK, CK[1:]))]
    print('  operator 0 then > 0 later (should be impossible):', len(back))
    # continuing the argument: while operator holds copies, do new carrying items keep appearing?
    stall = [r for r in held if any(r['ck'][a]['perm_carry'] == r['ck'][b]['perm_carry'] for a, b in zip(CK[3:], CK[4:]))]
    print('  held runs where no NEW carrying item appears in some 500-step interval after step 1000:', len(stall))
    stall2 = [r for r in held if r['ck']['1000']['perm_carry'] == r['ck']['2500']['perm_carry']]
    print('  held runs with no new carrying item in steps 1000..2500:', len(stall2))
    for r in stall2[:5]: print('    e.g.', r['tid'], r['path'], {k: (r['ck'][k]['op_ua'], r['ck'][k]['perm_carry']) for k in CK})
