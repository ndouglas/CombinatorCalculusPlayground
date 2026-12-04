# verify the exact two-counter template of the canonical path of h8 1472 = S (S S (S S)) S (S S S), Y at LLRRR (y = S):
#   A = S S S, P = S A, Z = S Y A P, N_0 = Z, N_{i+1} = S P N_i;
#   epoch m >= 1:  Z N_m, A P N_m, S P N_{m-1} N_{m+1}, S P N_{m-2} N_{m+1}, ..., S P N_0 N_{m+1}, then epoch m+1
from j10_lib import *
from j10_live import counts
st, o = trace_nodes('S (S S (S S)) S (S S S)', 'LLRRR', 40)
p = st.parse
A = p('S S S'); P = st.app(S, A); Z = st.app(st.app(st.app(S, Y), A), P)
N = [Z]
for i in range(60): N.append(st.app(st.app(S, P), N[-1]))
def sp(a, b): return st.app(st.app(st.app(S, P), a), b)
pred = [o['U'][0], o['U'][1], o['U'][2]]   # L1..L3 prefix: printed below
m = 1
seq = []
while len(seq) < 60:
    seq.append(('Z N_%d' % m, st.app(Z, N[m])))
    seq.append(('A P N_%d' % m, st.app(st.app(A, P), N[m])))
    for j in range(m - 1, -1, -1): seq.append(('S P N_%d N_%d' % (j, m + 1), sp(N[j], N[m + 1])))
    m += 1
U = o['U']
# align: find where U[1] sits in seq
off = [i for i, (_, x) in enumerate(seq) if x == U[1]]
print('outcome', o['outcome'], o['why'], 'levels', len(U), 'U[1] at seq index', off)
k0 = off[0]
ok = all(U[l] == seq[k0 + l - 1][1] for l in range(1, len(U)))
print('levels 2..%d match the template exactly:' % len(U), ok)
print('L1 =', st.show(U[0]))
for l in range(1, 12): print('L%d = %s' % (l + 1, seq[k0 + l - 1][0]))
print('live copies per level:', [counts(st, u)[1] for u in U], 'UA copies:', [counts(st, u)[0] for u in U][:12])
