# Stage 407b: SUMMARY of the relation census survivors (probes/stage407_census_*.jsonl from stage407_census.py).
# The census classifier fits a label to the KNOWN points only, so a survivor dominated by U (fuel-out) points carries
# little information. Here every survivor is binned by its U count on the [0,24]² grid, and the RELIABLE ones
# (U ≤ UMAX) are re-classified and printed as grids, grouped by identical H-sets (H vs not-H), smallest witness first.
# Also reported: survivors whose H-set, on the region a, d ≥ 2 and ignoring U, is the complement of a line
# (a "co-tester": everything halts except one line).
# Usage: python3 probes/stage407_census_summary.py 10 probes/stage407_census_gen6.jsonl probes/stage407_census_gen7.jsonl …
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stage407_lib import classify
UMAX = int(sys.argv[1]); files = sys.argv[2:]
recs = []
for f in files:
    for line in open(f):
        r = json.loads(line); r['src'] = os.path.basename(f); recs.append(r)
def nU(r): return sum(x.count('U') for x in r['rows'])
bins = {}
for r in recs:
    u = nU(r); b = '0' if u == 0 else '1-10' if u <= 10 else '11-60' if u <= 60 else '61-200' if u <= 200 else '>200'
    bins[b] = bins.get(b, 0) + 1
print(f"survivors {len(recs)} from {files}")
print("-- by U count on the 625-point grid:", {k: bins[k] for k in sorted(bins)})
rel = [r for r in recs if nU(r) <= UMAX]
groups = {}
for r in rel:
    key = ''.join(x.replace('N', '-').replace('U', '?') for x in r['rows'])
    groups.setdefault(key, []).append(r)
print(f"\n-- RELIABLE survivors (U ≤ {UMAX}): {len(rel)} families, {len(groups)} distinct halting sets")
for key, L in sorted(groups.items(), key=lambda kv: (len(kv[1][0]['t']), kv[1][0]['t'])):
    L.sort(key=lambda r: (len(r['t']), r['t'])); r = L[0]
    c = classify(r['rows'])
    print(f"\n  {r['t']}   [{r['src']}; {len(L)} families with this set; U {nU(r)}; class {c}]")
    for d in range(0, 13): print(f"     d={d:2d} {r['rows'][d]}")
# co-testers: in the region a, d >= 2 the non-H known points all lie on one line a = p d + q
print("\n-- CO-TESTERS (non-H known points on a, d ≥ 2 all on one line a = p·d + q, ≥ 8 such points; any U count):")
seen = set()
for r in sorted(recs, key=lambda r: (len(r['t']), r['t'])):
    pts = [(a, d) for d, row in enumerate(r['rows']) for a, f in enumerate(row) if a >= 2 and d >= 2 and f == 'N']
    if len(pts) < 8: continue
    for p in (1, 2, 3):
        qs = {a - p * d for a, d in pts}
        if len(qs) == 1:
            key = ''.join(x.replace('N', '-').replace('U', '?') for x in r['rows'])
            if key in seen: break
            seen.add(key)
            print(f"   {r['t']}   non-halting (certified) exactly on a = {p}d + {qs.pop()} in the region; U {nU(r)}  [{r['src']}]")
            break
