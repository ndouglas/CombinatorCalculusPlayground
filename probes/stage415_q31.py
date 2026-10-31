# Stage 415: Question 31 of Barendregt–Endrullis–Klop–Waldmann, "Dance of the Starlings" (Springer 2017, DOI
# 10.1007/978-3-319-68732-2_5): "Are there non-convertible (finite) S-terms having equal Böhm trees?"
# YES, cheaply: for any no-hnf X, the Böhm trees of X S and X (S S) are both ⊥, and the pair is non-convertible by the
# peeling lemma (`joinable_app_iff_of_noHnf`, Universality/InfSpine.lean) because S and S S are distinct normal forms.
# This script: (1) the smallest no-hnf S-terms (heuristic: no hnf within HCAP head steps; 7-leaf divergent terms DO
# have hnfs); (2) the witness pair and its INF approximants, which differ exactly in the bottom item; (3) a check that
# no small no-hnf term reproduces itself under head reduction (X ->h^k X e1..em), which would have certified NoHnf X
# without Waldmann's automaton — none exists at <= 8 leaves within 2,000 steps, so NoHnf X rests on Waldmann (cited).
import sys
sys.setrecursionlimit(1000000)
from stage412_conv_probe import S, terms, spine, head_step, show, leaves
import stage413_inf as I
for n in range(1, 12):
    nh = [t for t in terms(n) if I.nf(t) is None and I.hnf(t) is None]
    if nh: break
print(f"smallest no-hnf S-terms: {n} leaves, {len(nh)} of them; first: {show(nh[0])}")
print(f"7-leaf divergent terms all have hnfs: {all(I.hnf(t) is not None for t in terms(7) if I.nf(t) is None)}")
X = nh[0]
a, b = I.INF((X, S), 3), I.INF((X, (S, S)), 3)
print(f"witness: X S vs X (S S) with X = {show(X)}; INF_3 equal? {a == b}; bottom items: {a[1]} vs {b[1]}")
reps = 0
for X in nh:
    sx = spine(X); u = X
    for k in range(1, 2001):
        u = head_step(u)
        if u is None or leaves(u) > 200000: break
        su = spine(u)
        if len(su) > len(sx) and su[:len(sx)] == sx: reps += 1; print("  self-reproducing:", show(X), "at step", k); break
print(f"head-self-reproducing no-hnf terms at {n} leaves: {reps} of {len(nh)}")
