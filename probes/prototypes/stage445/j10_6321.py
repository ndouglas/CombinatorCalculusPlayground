# h8 6321 = S (S S S) (S S) (S (S S)) S, Y at LR (y = S (S S)): verify the template
#   G = S S Y, M_0 = S Y (S S Y), M_{i+1} = G M_i;  nodes G M_j M_m (j = m-2 .. 0) between 'big' nodes
# and run the whole-tree BFS with a larger budget
import sys, json
from j10_lib import *
from j10_live import counts
import j10_bfs
st, o = trace_nodes('S (S S S) (S S) (S (S S)) S', 'LR', 40)
G = st.parse('S S Y'); M = [st.parse('S Y (S S Y)')]
for i in range(30): M.append(st.app(G, M[-1]))
def g(a, b): return st.app(st.app(G, a), b)
lab = []
for l, u in enumerate(o['U']):
    hit = [(j, m) for m in range(30) for j in range(m) if g(M[j], M[m]) == u]
    lab.append(hit[0] if hit else None)
print('outcome', o['outcome'], o['why'])
print([(l + 1, x) for l, x in enumerate(lab)])
print('M_0 is an {S,Y} normal form with Y at E1 and E2; live copies per level', [counts(st, u)[1] for u in o['U']])
j10_bfs.NODES_MAX = int(sys.argv[1])
print('BFS', j10_bfs.bfs('S (S S S) (S S) (S (S S)) S', 'LR'))
