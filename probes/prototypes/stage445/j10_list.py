# the level-cap runs of the Stage 444 census -> j10_cap.tsv (set, tid, path)
import json
SP = '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad'
with open('j10_cap.tsv', 'w') as fh:
    n = 0
    for s in ('h8', 'rnd', 'a3'):
        for l in open(SP + '/s444_%s.jsonl' % s):
            r = json.loads(l)
            if r['outcome'] == 'budget' and r['why'] == 'levels':
                fh.write('%s\t%s\t%s\n' % (s, r['tid'], r['path'])); n += 1
print(n)
