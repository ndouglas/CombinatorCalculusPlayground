"""Re-join the 5 Stage 447 controls the census BFS (maxsize 60 / maxn 400) left with join=None, under the larger
budget maxsize 400 / maxn 20000. Run from probes/: python3 -B prototypes/stage447/ctrl_rejoin.py"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from stage447_sep import read_set, joinsearch, parse

rows = read_set('ctrl')
for i in (267, 357, 360, 375, 385):
    t, u, lab = rows[i][:3]
    print(i, lab, 'joined' if joinsearch(parse(t), parse(u), maxsize=400, maxn=20000) else 'NOT joined')
