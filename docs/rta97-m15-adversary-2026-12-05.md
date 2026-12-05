# M15: trying to refute C33 / C33′ (regular separability of non-convertible S-terms), 2026-12-04

> Editor's note (Stage 447 final review): the conclusion "a counterexample must be a divergent engine comparing two
> growing numerals" (§3, Verdict) is a heuristic, not a necessary condition: Theorem 2 is a sufficient criterion for
> non-separability, and the coset regime (§3c) is proved only for an abstract model. Read it as "a counterexample of
> the pumping-template kind".

Scope: paper plus Python scratch under `scratchpad/m15/`. No commits, no edits to tracked files, no subagents. Every run
was one local Python process under `memguard.sh 3000` (peak 484 MB, in `e7d.py`; everything else ≤ 120 MB). No lefford use. No processes are left running.

Labels: **[proved]** a paper proof given here; **[proved mod cert]** a paper proof that uses a Python-checked automaton
certificate (L14's independent `check()`); **[measured]** a script result; **[conj]** conjectural; **[cited-memory]**
a standard result I did not re-fetch.

Notation:
- R*(t) is the set of reducts of t; [t] is the convertibility class of t.
- "Separable" means there are regular, →-closed L₁ ∋ t and L₂ ∋ u with L₁ ∩ L₂ = ∅ (L14 §C.1: equivalent to a
  `TreeAut` certificate).
- C33: every non-convertible pair is separable. C33′: some reducts of the two terms are separable.

## Verdict

**NO COUNTEREXAMPLE FOUND. No family of pairs resisted the separator once reducts were allowed.**

I did, however, pin down what any refutation has to contain, and that is narrow.

1. **The refutation template is proved.** It is a pumping criterion (§2): a reduct family whose numerals collide
   modulo every period refutes C33. A version that also refutes C33′ is given.
2. **Pure S blocks the template in three places [proved]:**
   - (a) Every pair with a normalising member is separable. Pure-S reduction never shrinks a term, so a normal form's
     class is finite. This is exactly where the {S,C} equality tester's obstruction dies.
   - (b) Copies of a reducible subterm carry no convertibility-relevant correlation.
   - (c) If the numerals are inert passengers moved by uniform engines, convertibility on the numeral grid is a coset
     relation. Residual finiteness of ℤᵏ then separates any two classes.
3. **What a counterexample needs [proved, given (a)–(c)].** It must be a pure-S engine that, *during divergence*,
   repeatedly compares two growing numerals and branches on the result: a comparator whose join relation is not a
   coset relation. That is strictly more than the {S,C} equality tester, which compares two *fixed* numerals once and
   needs C to consume them. The project's {S,C} loop laws (C22, C29: loop maps are copy pumps, self-metered Jordan-2
   maps or rotations) would, if they transfer to S, forbid it [conj].
4. **C33 is the CL(S) analogue of residual finiteness [proved].** Separable ⇔ some finite-index congruence keeps the
   two (→ ∪ ≡)-closures apart (§1). The parallel procedure is McKinsey's / Mal'cev's algorithm for finitely presented
   residually finite algebras [cited-memory]. The group-theoretic non-examples (Baumslag–Solitar BS(2,3), "a ↦ a² vs
   a³") are exactly the "ratio" collisions of §2. Their S-analogue is the comparator of item 3.

**Experiments [measured].**
- Sawtooth twin pairs up to (j, b) = (128, 128) separate with G0 at |subterms| + O(1) states.
- 72 INF-equal variants of candidate 1 were run (§4.3).
- 72 adversarial variants of candidate 1 (twin nested deeper, inside towers, nested contexts) all separate with G0, at
  ≤ 57 states.
- **One family resisted, the numeral reader F(j, b) = T_j c (T_{b+1} c) S (§4.2).**
  - Every direct separator fails on all 9 same-b pairs (G0 on all 630 grid pairs).
  - An hnf-descent identity, F(j, b) →⁴ S F(j−1, b) (…), reduces each pair to (F(k, b), F(0, b)), where k is the gap in
    j.
  - With certificates for k ≤ 5, that **proves** non-convertibility for every gap ≤ 5 at b ≤ 4.
  - Lifting gives C33′ separations whose size does not depend on j (one 45-state automaton at every depth through 32).
  - Gaps ≥ 6 are open: the K3 abstraction caps, and no join was found.
  - The resistance is the tool's. These are fixed pairs with no generator, so no pumping argument applies.

---

## 1. Separability, congruences, residual finiteness

**Proposition 1 (characterisation) [proved].** For a finite-index congruence ≡ on ground S-terms (compatible with
application), let Cl_≡(x) be the least set that contains x and is closed under → and under ≡. Then:

> (t, u) is separable ⇔ there is a finite-index ≡ with Cl_≡(t) ∩ Cl_≡(u) = ∅.

*Proof.*
- (⇐) Cl_≡(x) is a union of ≡-classes. There are finitely many classes, and a union of classes of a finite-index
  congruence is recognisable (Gécseg–Steinby [cited-memory]). Cl_≡(x) is →-closed by construction.
- (⇒) Let ≡ be the joint Myhill–Nerode congruence of (L₁, L₂). It has finite index. Lᵢ is ≡-saturated and →-closed and
  contains tᵢ, so Cl_≡(tᵢ) ⊆ Lᵢ. ∎

Consequences:
- **C33 says that "non-convertible" is witnessed in some finite quotient.** This is the term-rewriting form of residual
  finiteness. For residually finite finitely presented algebras, "enumerate proofs ∥ enumerate finite quotients" decides
  the word problem (McKinsey 1943; Mal'cev; Evans 1969 [cited-memory]). The L14 procedure is this algorithm, with
  "quotient" replaced by "reduction-closed finite congruence".
- **Corollary 1a [proved].** If [t] is a regular language, then (t, u) is separable for every u ≁ t.
  - Take L₁ = [t] and L₂ = complement of [t].
  - Both are →-closed, because w → w′ implies w ~ w′.
  - So **C33 ⇐ RC**, where RC says "every convertibility class is regular".
  - A refutation of C33 must use two non-regular classes.

## 2. The refutation template (pumping)

**Theorem 2 (pumping criterion) [proved].** Assume the following:
- F is a one-hole context, X is a term, and N_n = Fⁿ[X];
- D is a two-hole context;
- t ≁ u, and for all n ≥ n₀:
  - (T) D[N_{2n}, N_n] ∈ R*(t);
  - (U) D[N_n, N_n] ~ u.

Then (t, u) is **not** separable.

*Proof.*
1. Let L₁ ∋ t and L₂ ∋ u be regular and →-closed. Take a complete deterministic bottom-up automaton for L₁, with run
   state q(·).
2. The sequence q(N_n) is generated by the map q ↦ δ_F(q) on a finite set, so it is eventually periodic, say with
   preperiod k and period p.
3. For n ≥ max(k, n₀) with p | n, we get q(N_{2n}) = q(N_n). By compositionality,
   q(D[N_{2n}, N_n]) = q(D[N_n, N_n]).
4. By (T), D[N_{2n}, N_n] ∈ L₁, so D[N_n, N_n] ∈ L₁.
5. By (U), D[N_n, N_n] and u have a common reduct r. Since L₁ is closed, r ∈ L₁; since L₂ is closed, r ∈ L₂. ∎

Remarks on the theorem:
- **Generalisation.** The diagonal and the slope-2 line can be replaced by any two sets of numeral tuples that collide in
  every finite quotient: for each p and each threshold, some t-point ≡ some u-point (mod p), with both above the
  threshold. Numerals can be replaced by any pumpable regular family (lists, trees).
- **C33′ version.** If (T) and (U) hold with t, u replaced by every pair of reducts (t′, u′), C33′ fails too. This
  needs a generator that never dies: every reduct of t must still produce the whole family.
- **Necessary consequences.** Each of these follows from the hypotheses:
  - (i) t and u are not WN (§3a);
  - (ii) [t] and [u] are not regular (Cor. 1a);
  - (iii) all the D[N_{2n}, N_n] are mutually convertible, and so are all the D[N_n, N_n], but the two families are
    not convertible to each other.

## 3. What blocks the template in pure S

**(a) Size monotonicity kills every WN-based obstruction [proved].**
- In pure S, S x y z → x z (y z) changes the leaf count by |z| − 1 ≥ 0.
- Hence every member of [n], for a normal form n, reduces to n, so has size ≤ |n|. **Normal-form classes are finite**,
  hence regular.
- By Cor. 1a, **every pair with a WN member is separable**. C33 is entirely about pairs of non-WN terms.
- **Contrast with {S, C}.** There C x y z → x z y deletes a leaf. The proved tester `scEq a d = N_d N_a N_d P Q`
  (Stage 406) normalises exactly on a = d, to *one* closed normal form independent of d.
- Feeding Theorem 2 a non-WN {S,C} generator t with reducts `scEq(2n, n)`, paired with u = that normal form, would give
  a non-separable {S,C} pair [conj: such a generator is not constructed].
- So the size law, which is also behind Waldmann's regularity of WN, is the S-specific fact that blocks the
  neighbouring-basis obstruction.

**(b) Copy independence [proved].**
- If s →* s′, then C[s, s] ~ C[s, s′] ~ C[s′, s′].
- So the stages of two copies of a reducible subterm never carry a convertibility invariant.
- Unbounded convertibility-relevant correlation must therefore live in (i) normal-form or permanently inert data, or
  (ii) engine state.

**(c) Inert numerals form a coset regime [proved for the abstract model].**
- *The model.* Numerals sit in inert slots of finitely many contexts. Engines rewrite the context and add constant
  vectors to the slot values (copy pumps, translations). Assume every cycle is available from every point (no guards).
- *Joinability.* Then x ↓ y ⇔ x − y ∈ Λ − Λ = H, where Λ is the monoid of cycle vectors and H is the group it
  generates. So classes on the grid are cosets of H.
- *Separation.* Distinct cosets x₀ + H and y₀ + H are separated by a finite-index subgroup K ⊇ H (residual finiteness of
  ℤᵏ/H [cited-memory]). Reading the numerals mod the exponent of ℤᵏ/K is recognisable, so the pumping collision of
  Theorem 2 cannot occur.
- *Shared context.* Pumping changes only numerals, so the t-points and u-points must share D. The class of t must
  contain the whole line (2n, n) and the class of u the diagonal. Under (c) this forces (2, 1) and (1, 1) into H.
  Those generate ℤ², so t ~ u. **The template needs D's join relation to be non-coset**: whether the (1, 1) or the
  (2, 1) move is available must depend on the numeral values.
- *Affine maps.* Under the C29 shapes (Stage 410), joinability classes are still profinitely separated [proved for
  those maps]:
  - a self-metered Jordan-2 map (a, b) ↦ (a + b, b) has classes {b = b₀, a ≡ a₀ mod b₀}, and b₀ is a fixed number;
  - a rotation has finite classes.

**(d) No infinite normalising twin families [proved].**
- Suppose Wₐ v →* N for all a, with one fixed N. By (a), |Wₐ| < |N|, so the family is finite.
- So latent data that is "neutral when applied" (the candidate-1 mechanism) cannot be numeral-indexed through
  normalising twins.
- G7 found no non-normalising twins ≤ 14 leaves [measured, G7].

**What a counterexample must be [proved, given (a)–(d)].**
- A pair of non-WN terms whose reducts carry, in a shared context, ≥ 2 growing normal-form or inert numerals.
- The terms' convertibility depends on a non-coset relation between those numerals (order, equality, ratio).
- So the context's divergent dynamics must branch on comparisons of *growing* numerals, at every cycle. That is a
  ratio-keeping comparator engine.
- Nothing like this is known in pure S. The richer {S, C} has only a one-shot comparator of fixed numerals, plus laws
  (C22 independence, C23 layers, C29 self-metering) saying that its loops cannot transfer or refill.
- **This is the evidence-backed proof strategy:**
  - (S1) a numeral-regime law for pure S: loop maps on inert or engine-held numerals are copy pumps, self-metered maps
    or rotations;
  - (S2) a reduction of arbitrary divergent pairs to that regime: the "INF + latent data" invariant of L14 (H1/H2).
  - Together they would give profinite closure of ~, i.e. C33′ [conj].

## 4. Experiments (`scratchpad/m15/`)

**4.1 Sawtooth twin pairs at large (j, b)** (`e1_saw.py`) [measured].
- Pairs `saw2F j b twinᵢ`, P1 and P3, at (j, b) ∈ {(0,0), (0,32), (0,64), (0,128), (16,16), (32,32), (64,64), (128,0),
  (128,128)}. All 18 separate with **G0**.
- States: 26 at (0, 0); 58 at (0, 32); 90 at (0, 64); 154 at (0, 128) and (128, 128); 153 at (128, 0). Transitions are
  ≤ 1,261.
- The state count is the number of subterms plus a constant. Nothing grows with the INF-agreement depth b + 3 + [j = 0].

**4.2 The numeral reader F(j, b) = T_j c (T_{b+1} c) S**, with T_n x = (S S)ⁿ x and c = S (S S) (S S)
(`e4_sawgrid.py`, `e4b.py`, `e5_curve.py`, `e6.txt/e6.jsonl`, `e7.py/e7.out`, `e7b.py`, `e7d.py`, `e7e.py`).
This is the only family that resisted.

- **G0 separates none** of the 630 grid pairs (j, b ≤ 5) for each y ∈ {S, S S, c, P1₁} [measured].
- **The full direct ladder** (G0–G4, then the value ladder, 3 s per level):
  - pairs with different b separate (K3Wall / K4W);
  - **all 9 same-b pairs with j, j′ ≥ 1 FAIL** (j < j′ ≤ 3, b ≤ 2), and no bounded join was found;
  - the e5 curves (F(2n, n) vs F(n, n) and F(n+1, n) vs F(n, n), n ≤ 8) all FAIL [measured].
- **The unfolding identities [proved; checked by script].** Let Φ_b(X) = S X (T_b c S X). Then:
  - F(j, b) →⁴ Φ_b(F(j−1, b)) for j ≥ 1 (head steps). By hand: T_j c a S → S a (T_{j−1} c a) S → a S F(j−1, b) and
    a S X →² Φ_b(X), with a = T_{b+1} c. Checked for j < 8, b < 6.
  - F(0, b) →⁵ Φ_{b+1}(F(b+1, b+1)). Checked for b < 8.
  - So the INF of F(j, b) is a Y/Θ-like infinite Φ-spine with index word b^j (b+1)^{b+2} (b+2)^{b+3} ….
- **Proposition 3 (descent) [proved].** Φ_b(X) is an hnf that is never root-reduced, so Φ_b(X) ~ Φ_b(X′) ⇔ X ~ X′.
  Hence:

      F(j+k, b) ~ F(j, b)  ⇔  F(k, b) ~ F(0, b).

- **Frontier of direct separation for (F(k, b), F(0, b))** (`e7e.py`, G0/G1 then K2Wall/K3Wall/K3W/K4W) [measured]:
  - k ≤ 5, b ≤ 4: all 25 separate with K3Wall. Sizes are 39–137 states, rising about 25–30 states per step of k
    beyond b.
  - k = 6, 7, 8: FAIL. K3Wall hits the configuration cap.
  - With larger caps (20 M configurations), (F(n, n), F(0, n)) for n = 5, 6, 8 still caps (487–843 states, ≤ 484 MB).
    The failure is the abstraction's (truncation depth 3), not evidence about the pair.
- **Corollary [proved mod cert].** F(j, b) ≁ F(j′, b) for every j, j′ with 1 ≤ |j − j′| ≤ 5 and every b ≤ 4.
  - For |j − j′| ≥ 6, non-convertibility of the same-b pairs is **open** (no certificate, no join).
  - Proposition 3 reduces each gap k to the single pair (F(k, b), F(0, b)). By the identity it reduces further to
    (F(k−1, b), F(b+1, b+1)), a different-b pair.
- **C33′ by hnf lifting [measured].** `hsep.py` head-normalises both sides, recurses into components, lifts a component
  separation through {S w v : w ∈ L}, and tries the base ladder at each depth.
  - On (F(n+1, 1), F(n, 1)), n ∈ {1, 2, 3, 4, 6, 8, 12, 16, 24, 32}: **SEP at depth n with the same 45-state K3Wall
    automaton** each time. Time is 1.6 s → 125 s, spent on failed base attempts at the upper layers.
  - On (F(2n, n), F(n, n)): SEP at depth n for n = 1–4 (45, 53, 61, 69 states). From n = 6 it fails, because the base
    pair (F(n, n), F(0, n)) is past the k ≥ 6 frontier above.
- **Reading.**
  - The resistance is the separators', not the pairs'. Direct automata must follow a difference n hnf-layers down a
    first-component spine, and the K-truncation cannot.
  - Where a base certificate exists, lifting gives a C33′ separation whose size does not depend on n.
  - Nothing here is a C33 obstruction: every pair is a fixed pair with no generator, so Theorem 2 does not apply.
  - The open part is narrow and concrete: a k-uniform certificate for (F(k, b), F(0, b)) [conj: exists, size linear
    in k].
  - Side observation [measured]: a BFS over corresponding hnf components found no arity clash within depth 40 for
    (F(1, 1), F(0, 1)) (`bfsep.py`; nodes without an hnf within 400 head steps were skipped). Yet K3Wall separates the
    pair. The distinction may be one INF does not show (cf. §39), but this is unchecked.

**4.3 Adversarial variants of candidate 1** (`e3_gen.py`, `e3.txt`, `e3_run.py`, `e3.jsonl`) [measured].
- The variants are built from C₀ = S S S B T with each of the twins P1–P4:
  - B = Sᵏ(Y) for k = 1…6;
  - T replaced by (S S)ᵐ-towers over T, m = 0…3;
  - the twin also inside T;
  - an extra twin argument;
  - C₀ applied to S;
  - derived twins S S Y, S Y S, S (S S) Y in the hole;
  - C₀ nested in its own hole;
  - a sawtooth around the twin in B.
- **72 of 72 separate directly with G0**, at ≤ 57 states and < 0.1 s each. The reduct fallback was never needed.
- I did not check INF-equality of each variant. The certificates prove non-convertibility either way.

**4.4 What I did not do.**
- The comparator census (`e2_grid.py`) was aborted. Trajectory-intersection classes only merged *normalising* grid
  points (equal normal forms), which §3a makes irrelevant, so it measured the wrong thing.
- A real comparator search needs a divergent-join oracle and generator detection. That is a lefford-scale project.

## 5. Next steps (conjectural)
1. Promote `hsep` (hnf lifting) into the L14 ladder. It is a cheap, sound C33′ amplifier. Test on 12-leaf refuted pairs.
2. State and attack (S1) for pure S: the pure-S analogue of C29. A census of loop maps on (S S)-tower numerals inside
   divergent engines would be the decisive evidence, either a comparator or the three loop shapes only.
3. RC (regular classes) is a cleaner, stronger target. Its WN part is proved (finite classes). Refuting RC needs only a
   pure-S engine with two inert numerals incremented in lockstep (class ∩ grid = a translate of the diagonal), which is
   much weaker than a comparator. A cheap generator search could settle RC either way, and an RC refutation would show
   that C33 needs genuine over-approximation.
