import json, collections
Y1s='(S (S (S S) S) (S S S))'; Y2s='(S (S S (S S S)) (S (S S S) S))'
out = collections.defaultdict(list)
for l in open('../g7_ctx_P1.jsonl'):
    r = json.loads(l)
    c = r['ctx']
    toks = c.replace('(', ' ( ').replace(')', ' ) ').split()
    a = ' '.join(Y1s if x == 'Y' else x for x in toks).replace('( ', '(').replace(' )', ')')
    b = ' '.join(Y2s if x == 'Y' else x for x in toks).replace('( ', '(').replace(' )', ')')
    out[r['cls']].append('%s | %s | ctx7 %s ctx=%s' % (a, b, r['cls'], c.replace(' ', '_')))
for k, v in out.items():
    open('ctx_%s.txt' % k, 'w').write('\n'.join(v) + '\n')
    print(k, len(v))
