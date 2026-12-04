# enumerate all round-property y (<= 12 leaves) in (n, terms order); write e5_ys.jsonl with route-class join
import sys, json, time
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
from d4_lib import *
P = '/Users/nathan/Projects/CombinatorCalculusPlayground/probes/'
def load(f): return {json.loads(l)['y']: json.loads(l) for l in open(P + f)}
r437, r438, r439, r440 = load('stage437_rerun567.jsonl'), load('stage438_rerun235.jsonl'), load('stage439_rerun224.jsonl'), load('stage440_rerun183.jsonl')
def cls437(y):
    if y not in r437: return None
    if r437[y]['status'] == 'ok': return 't437'
    if r438[y]['status'] == 'ok': return 't438'
    if r439[y]['status'] == 'ok': return 't439'
    if r440[y]['status'] == 'ok': return 't440'
    return 'open'
t0 = time.time(); out = open('e5_ys.jsonl', 'w'); i = 0
for n in range(1, 13):
    for y in terms(n):
        q, l = round_ok(y)
        if not q: continue
        out.write(json.dumps({'i': i, 'y': y, 'n': n, 'q': q, 'c437': cls437(y)}) + '\n'); i += 1
print(i, round(time.time() - t0), 's', peak_mb(), 'MB')
