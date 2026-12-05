import json,collections,glob,sys
for f in sorted(glob.glob(sys.argv[1] if len(sys.argv)>1 else 'gf_*.jsonl')):
    R=[json.loads(l) for l in open(f)]
    if not R: continue
    c=collections.Counter(r['r'] for r in R)
    lv=collections.Counter(r['cert']['level'] for r in R if 'cert' in r)
    st=[r['st'] for r in R if 'st' in r]
    print(f,len(R),dict(c),'levels',dict(lv),'states max/med', (max(st), sorted(st)[len(st)//2]) if st else None,'max sec',max(r['sec'] for r in R))
