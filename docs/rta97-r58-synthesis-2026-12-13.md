# R58: the decidability architecture after C55's refutation. What still suffices, a recomputed minimal open set, and how far the twin phenomenon can be handled uniformly (Stage 510, synthesis)

**Scope.** Docs only. An independent adversarial review was applied (0 blocking, 3 major, 9 minor, all applied;
Review note at the end). This report reads R53 (`docs/rta97-r53-synthesis-2026-12-12.md`), the
recons R54–R57, `docs/rta97-notes.md` §§95–102, STATUS.md and the kernel files `Universality/{C45, C43P, C43PTwin,
SpineBottom, SpineHole, TwinFamilies, TwinSchemas, TwinKappa, HnfAut}.lean`. Every kernel name cited was grep-checked
in the source. Light computations on the laptop only (§4.6; each run ≤ 160 MB RSS, ≤ 10 min); lefford not used. Scratch:
`/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/s510/`.

**Labels.**
* [kernel]: a named Lean theorem, axioms ⊆ {propext, Quot.sound}.
* [paper, reviewed]: argued in a recon report and adversarially reviewed.
* [paper, Rnn]: argued in recon Rnn, not (or only partly) reviewed, as that recon says.
* [paper, R58]: argued here for the first time; adversarially reviewed only as far as the Review note says. Treat with care.
* [paper sketch, review — unreviewed]: an argument supplied by the R58 reviewer, checked against the BEKW table only,
  and not itself independently reviewed.
* [checked in Python]: a finite computation with an exact per-item check (table evaluations, symbolic normal forms;
  "exhaustive on finite R₀ graphs": the whole R₀-reduction graph of K[y] is finite and was enumerated, so a negative
  token search is a proof, not a cap).
* [measured]: a count from a semi-decision or a capped search; a negative says nothing beyond its caps.
* [conjecture]; heuristic.

**Twin notions.** A *free-atom twin pair* is R56's notion: τ₁, τ₂ closed, K-free, normal, distinct, with a common
normal form of τ₁ a and τ₂ a for a fresh atom a (`TwinKappa.Free.NfTwin1` on the `C45.GT` copies). It implies
`C43P.TwinPair` (joinable under every closed application) by substituting a closed v for the atom (the mechanism of
`TwinKappa.ev_steps`; not yet one kernel lemma), not conversely. §4.3 needs the free-atom notion (indeed only a common
reduct, `Free.TwinAt 1`); §4.2 and (T2), (T3) need only `TwinPair`. Unless said otherwise, "twin pair" in C44′, AR and
C57 means a free-atom twin pair.

---

## 0. Verdict in one paragraph

C55's refutation (`TwinKappa.not_C55`, `C55_infinitely_many_counterexamples` [kernel]) breaks **no kernel link and no
route that was stated per twin pair**. The kernel's twin layer was already generic: `C43P.TwinPair` is a structure
(K-free, normal, distinct, `∀ v, Joinable (τ₁ v) (τ₂ v)`), H (`CertAut.Hacc`) does not depend on the pair, and
`C45.joinable_of_Hacc`, `exposed_not_joinable`, `not_joinable_of_inPM` and `joinable_iff_Hacc_on` take an arbitrary pair.
What C55 was carrying was two **class-invariant facts**: EQ (equal BEKW state σ and right-spine height ρ on both sides)
and **σ-confinement** (every irreducible pair has σ ∈ {23, 24, 25}). This report proves the **st half of EQ generically**
(§4.2: the BEKW table makes "equal application rows" force equal states on normal terms) [paper, R58 + table check], and
proves **twin-rule irrelevance (C42 ≡ C43) for every irreducible arity-1 free-atom twin pair** (R56's twin law: a common
normal form after one fresh atom; §4.3: every such side has M-value 4) [paper, R58 + table check; the closed-v
`C43P.TwinPair` alone does not give a template, so this needs the free-atom law]. It also finds that **σ-confinement is
needed by route T as stated**: the R₀ visibility statement C49(σ) is **false at 13 of the 22 states** that arity-1 twins
can occupy, σ ∈ {6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 26, 31} (two explicit 8-leaf contexts K and K₂, §4.4)
[checked in Python, exhaustive on finite R₀ graphs; K also by hand], and holds at the other nine, {22, 23, 24, 25, 28,
29, 30, 32, 33}, on every H-rejected one-Y term with 8 or 9 leaves [measured]. A case analysis supplied by the review
(§3.2) reduces σ-confinement on the 13 bad states to two concrete residuals (σ = 10 with towers of different heights;
σ = 31, which needs an irreducible free-atom twin of shape `S c S`) [paper sketch, review — unreviewed]. So the twin
phenomenon can be handled uniformly **except** through two residual class facts, rh-EQ and σ-confinement, both now
small, concrete and finite-state flavoured. The minimal open set (§3) is: C44′ (C44 made precise over free-atom
twins, with arity collapse), σ-confinement (**C57**, registered here), C49 on the confined states (root case of
C56(b)), rh-EQ (the remaining half of C52), MH (C53) together with Lemma P's unchecked multi-hole step, and Q10 unless C44′ is stated over partial signatures.
C44′ remains the weakest link: its evidence is still vacuous through 18 leaves.

---

## 1. The implication chain, updated

### 1.1 Top link (unchanged)

**L0** [paper, trivial; R53 §1.1]. RTA #97 is decidable if every non-convertible pair has a witness from an r.e.,
kernel-sound family. Join search and witness search run in parallel; Church–Rosser (`conv_iff_joinable` [kernel]).
The algorithm never needs to *recognise* twins: twin-ness is r.e. and appears only in the completeness proof. This is
the main reason C55's failure is harmless to the top of the chain.

**AC = C51** [conjecture]: every non-convertible pair has an *address witness* (distinct normal subterms / different
BEKW state / hnfs of different arity at one persistent SpineBottom address of K-free reducts). AC ⇒ decidable by L0
[paper, R53]. Address lift and `decidable_of_AC` are **still not in the kernel** (grep: no `decidable_of_AC`,
`address_lift`, `exposed_of_atom_address` in `Universality/`).

### 1.2 Route T (the twin route), restated per pair

```
RTA #97 decidable
  ⇐ L0 [paper, trivial]
  ⇐ every non-convertible (t, u) has a witness; strata:
(S1) signature-different: a finite R33 conflict path is a witness          [kernel schema; general path ⇒ witness: paper R33]
(S2) Q10-partial: empty if Q10                                             [conjecture Q10; or fold into C44′]
(S3) deep-equal:
     ⇐ C44′: (t, u) is convertible to C[τ⃗¹] / C[τ⃗²], C a multi-hole context,
             each (τ¹_i, τ²_i) an IRREDUCIBLE ARITY-1 FREE-ATOM twin pair
             (R56 sense; heterogeneous)                                    [conjecture; §2, §3.1]
        (C44′ includes "arity collapse" AR: every free-atom twin pair of any arity is a multi-hole
         substitution of irreducible arity-1 pairs; none irreducible at arity 2/3 ≤ 18 leaves) [measured, R57]
     ⇐ transfer of witnesses through common reducts (Lemma F, extract_persist)        [paper, R53]
     ⇐ for C[τ⃗¹] / C[τ⃗²]:
        (T1) Certified C ↔ Hacc C; H independent of the pair            [kernel: C45.certified_iff_Hacc]
        (T2) Hacc ⇒ joinable, any TwinPair, homogeneous fillings         [kernel: C45.joinable_of_Hacc]
             (a free-atom twin pair is a TwinPair by substituting the atom: the FreeTwin → TwinPair
              bridge, as in TwinKappa.ev_steps; not yet stated as one kernel lemma)
             heterogeneous fillings                                       [paper, easy: the certified reduct
                                                                            applies every hole; not in kernel]
        (T0) twin-rule irrelevance C42 ≡ C43 per pair, via twinCheck N    [kernel per template: C43PTwin.
                                                                            ycertified_iff_certified; P1–P4 instances]
             … for every irreducible arity-1 pair (free-atom twins;      [paper, R58 §4.3 + table check] NEW
               TwinPair alone gives no template N)
        (T3) H-rejected ⇒ witness:
             on P (any holes), P*A (one hole)                             [kernel: not_joinable_of_inPM,
                                                                            not_joinable_of_inPStarA (needs st, rh EQ)]
             st-EQ for every TwinPair                                     [paper, R58 §4.2 + table check] NEW
             rh-EQ                                                        OPEN (half of C52)
             residual one hole: C47(pair) ⇐ C49(σ_pair) + EQ              [paper, reviewed (R52 §2.2) + §98(2) sketch]
                C49(σ) needed only for σ ∈ Σ_irr := {σ of irreducible arity-1 free-atom twin pairs}
                Σ_irr ⊇ {23, 24, 25}                                      [kernel: P1/P2 (24), P3, κ (23), P4 (25)]
                Σ_irr ⊆ A2 (22 states)                                    [paper, via hnf_shape; checked]
                C49 (R₀) false at 13 of the 22 (explicit K, K₂)           [checked in Python, exhaustive on
                                                                            finite R₀ graphs; §4.4] NEW
                … holds at the other 9 on one-Y terms ≤ 9 leaves          [measured, §4.4]
                ⇒ σ-confinement C57: Σ_irr ⊆ Σ_good ⊆ those 9             OPEN (C57, new)
                C57 on the 13 bad states ⇐ (σ = 10: no irreducible        [paper sketch, review —
                  mixed-height tower twin) + (σ = 31: no irreducible        unreviewed; §3.2]
                  free-atom twin of shape `S c S`, c ≠ S)
                C49(σ) ⇐ C56(b) at the root (trivial)                     [paper, R57]
             reducible pairs, one-hole decompositions: compose contexts    [paper, trivial]
             multi-hole outside P_Z, heterogeneous: MH (C53)               OPEN; Lemma P's multi-hole R52 §2.2
                                                                            step is a paper gap inside it
```

### 1.3 What C55's failure breaks, and what survives

| R53 / R56 item | relied on finitely many classes? | status after C55 |
|---|---|---|
| R53 minimal set "C49(σ) for σ of each primitive class (P1, P2: 24; P3: 23; P4: 25)" | **yes** (a finite class list) | replaced by C49 on Σ_irr plus σ-confinement (C57). R53's fallback "at most the 22 states of A2" is **no longer harmless**: C49 (R₀) is false at 13 of them (§4.4) |
| C47 per class P1–P4 (§90) | yes | restated per pair / per σ in §98(2); fine |
| R56 "C55 + companion ⇒ EQ for every twin pair" | yes (C55) | **broken**; the st half is now proved generically (§4.2), the rh half is open |
| R56 "σ ∈ {23, 24, 25} for every irreducible pair" | yes (C55) | **broken**; it is the open statement C57 |
| per-family kernel lemmas (`TwinFamilies`, `TwinSchemas`, `TwinKappa`) as a *covering* of twin space | yes | they remain true [kernel] but cover nothing complete; they are instances of the generic layer |
| `twinCheck` instances `twinCheck_P1…P4` (C42 ≡ C43) | yes (per template) | generalised to every irreducible arity-1 free-atom twin pair (§4.3) |
| L0, AC ⇒ decidable, transfer, (T1), (T2), `exposed_not_joinable`, P, P*A, `TwinPair` lemmas | **no** (generic) | **unaffected** |
| C44 (deep-equal ⇒ twin substitution) | no (existential over pairs) | unaffected in form; must be made precise (§3.1) |
| C49 ⇒ C47 transfer | no (uses the class (ρ, σ) of the pair) | unaffected given EQ |

Net: C55 was never on the decision procedure's critical path; it was the *proof device* for EQ and σ-confinement. The
first is now done for st; the second must be proved another way or replaced.

---

## 2. Conjecture ledger C42–C57 (concise)

| id | statement (short) | status | evidence | dependencies / role |
|---|---|---|---|---|
| C42 | C[τ₁] ~ C[τ₂] ⇔ C is R_Y-certified | ≡ C43 for P1–P4 [kernel]; **≡ C43 for every irreducible arity-1 free-atom twin pair** [paper, R58 §4.3; needs the free-atom law, not only `TwinPair`] | — | redundant |
| C43 | C[τ₁] ~ C[τ₂] ⇔ C R₀-certified | ⇐ [kernel]; ⇒ [kernel] on L(H) ∪ P ∪ P\*A; open elsewhere | ≈ 398 k contexts, 1.8 M exposure rows (R52) | (T3) |
| C44 | deep-equal non-convertible ⇒ convertible to a (free-atom) twin substitution | OPEN-core, **weakest**; restated as C44′ (§3.1) | **vacuous**: 0 deep-equal non-convertible pairs with both sides ≤ 18 leaves (R54, modulo B18 hash joins); only twin-seeded populations (C₀[P1], 17 / 20) | (S3) |
| C45 | H accepts ⇔ certified | PROVED [kernel] | — | (T1) |
| C46 | H-rejected contexts expose (per pair, any holes) | OPEN-core = C47 (one hole) + MH | all census rows exposed | (T3) |
| C47 | one-hole H-rejected contexts in the gap expose | OPEN; ⇐ C49(σ) + EQ | 1.8 M rows (P1 ≤ 13, P2–P4 ≤ 12) | (T3) |
| C48 | AV(K), σ = 34 block | aux (rule V) | 209 M contexts ≤ 16; one-Y N = 10 all visible (R57) | root case of C56(a) |
| C49(σ) | R₀: unapplied y in every reduct ⇒ a bare-y address | OPEN-core **on Σ_irr only** | σ = 24 ≤ 12 (13 partly); σ = 23, 24, 25 on 953 §38 rows + 13,820 one-Y N = 10 (R57); **false at the 13 states σ ∈ {6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 26, 31}** (explicit K, K₂, §4.4) [checked in Python, exhaustive on finite R₀ graphs]; holds at the other 9 A2 states on all H-rejected one-Y terms ≤ 9 leaves [measured] | root case of C56(b) |
| C50 | no mute no-hnf S-term | aux | 251,409 terms ≤ 14 | C48 first step |
| C51 (AC) | every non-convertible pair has an address witness | OPEN, twin-free alternative | vacuous like C44 | top link |
| C52 (EQ) | twins share st and rh | **st half: proved for every arity-1 TwinPair** [paper, R58 §4.2]; **rh half OPEN** | EQ on all 1,613 pairs ≤ 19 / 18 leaves and on Θ, Ω_k, K(V) for all parameters [checked, R56/R57] | P\*A, XE, C49 ⇒ C47 |
| C53 (MH) | multi-hole / heterogeneous H-rejected contexts expose (outside P_Z) | OPEN-core | 4,000 contexts (R50); heterogeneous never tested | (T3) |
| C54 (D) | no infinite address-free descent (C48 setting) | OPEN; per-path form false on explored graphs (R57 §2.2) [measured]; C49 analogue false (R′) | — | superseded as a proof shape by C56 |
| C55 | irreducible arity-1 twins ⊂ Θ ∪ ⋃ Ω_k | **REFUTED [kernel]** (`TwinKappa.not_C55`, infinitely many: `C55_infinitely_many_counterexamples`) | κ = K(S), 14 / 18 | none any more |
| C56 | bounded item-distance (a) C48, (b) H-refined C49 at σ ∈ {23, 24, 25} | OPEN | d = 2 (a); d = 3 rows, ≤ 5 capped census (b) [measured, nodes that reach an address] | inductive strengthening of C48 / C49 |
| **C57 (new)** | **σ-confinement**: every irreducible arity-1 free-atom twin pair has σ ∈ Σ_good, where Σ_good is the set on which C49 (R₀) holds (Σ_good ⊆ {22, 23, 24, 25, 28, 29, 30, 32, 33}, by the 13 failures); minimal form σ ∈ {23, 24, 25} | OPEN (new); on the 13 bad states reduced to two residuals, σ = 10 mixed-height towers and σ = 31 `S (S S cᵢ) S` ⇔ `S cᵢ S` twins [paper sketch, review — unreviewed; §3.2] | all 58 irreducible pairs ≤ 19 leaves and all of Θ, Ω_k, K(V): σ ∈ {23, 24, 25} [checked]; no irreducible pair ≤ 19 leaves has shape `S (S S c) S` | replaces R56's C55 ⇒ σ ∈ {23, 24, 25} |
| AR | arity collapse: every free-atom twin pair (any arity) is a multi-hole substitution of irreducible arity-1 free-atom twin pairs | OPEN (R56's "companion"; folded into C44′) | 0 irreducible arity-2/3 pairs ≤ 18 leaves (R57) | without it, (T2) needs an H_k |
| Q10 | non-34 K-free terms have an hnf | OPEN-core unless folded | 13.4 M ≤ 16 + 100 k random | (S2) |

New: **C57** (σ-confinement), conjecture, registered here (C57 was unused; the last registered number was C56).

Also on record (not numbered): Theorem H [paper, reviewed, R55] (no hold of an inert atom; ingredient
`HeadSteps.hnf_shape` [kernel]); H1 emission, H2 no head open spiral [paper, modulo top termination (and Q10 for H1's
address half)]; Proposition R (an H-accepted infinite descent at gap 1) [paper, R56, reviewed]; Proposition R′ (an
H-rejected infinite descent, every node visible) [paper, R57, elementary + M table]; Lemma P (H-accepted descent
nodes can be pruned) [paper sketch, R57; one unchecked step = multi-hole R52 §2.2]; W never anchors [paper, reviewed];
R56's "bounded surfacing ≤ 8" **withdrawn** (R57 §2.2) [measured]; uniform parameter-depth bound refuted on the
evidence (Ξ_k) [measured + sketch].

---

## 3. The recomputed minimal open set

Route T needs **all** of the following; AC (C51) alone, or C33′ alone (route R), are the alternatives.

### 3.1 C44′ (C44 made precise) — weakest link

**Statement.** If (t, u) is non-convertible and has no finite conflict path (partial nodes compare equal), then (t, u)
is convertible to (C[τ⃗¹], C[τ⃗²]) for a multi-hole context C and irreducible arity-1 **free-atom** twin pairs
(τ¹_i, τ²_i) (R56 sense, §Labels; they are `TwinPair`s by substitution), possibly different at different holes. The
free-atom form is required because §4.3 (T0) uses it; with only `TwinPair` at the holes, (T0) has no template. This folds in Q10 (gap 3 of R53 §2.3), heterogeneous fillings (gap 2) and
arity (gap 1, via AR).
* **Tractability:** low. It is a ∀∃ statement over convertibility classes; no proof idea exists. Its natural proof
  would construct the twin pair from the pair's common infinite structure, which is exactly what the census cannot see.
* **Best evidence:** none non-vacuous. Every pair with both sides ≤ 18 leaves is either joined or separated at
  nesting ≤ 8 (R54, modulo the sample-replayed B18 hash joins); the only deep-equal non-convertible pairs ever seen are
  twin-seeded (C₀[P1] at 17 / 20 is the smallest). Random collisions (1.2 M terms), parameterised near-spirals
  (≤ 16 leaves) and parameter depth (≤ 18, Ξ_k aside) found nothing [measured].
* **Counterexample shape:** a deep-equal pair whose difference is never a twin: R53 §3.1's parameterised quasi-spiral
  `E x ⟶* P Q (E′ x)` with `E′ x ~ E x`, or a difference buried by an engine that grows without recurring (C29
  regime). Theorem H excludes the "hold in the operator" variant outright [paper, reviewed].

### 3.2 C57 σ-confinement (new)

**Statement (minimal form).** Every irreducible arity-1 free-atom twin pair has BEKW state σ ∈ {23, 24, 25}. (Weaker
usable form: σ ∈ Σ_good, the set where C49 (R₀) holds. C49 (R₀) is false at the 13 A2 states
{6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 26, 31} [checked in Python, exhaustive on finite R₀ graphs, §4.4], so
Σ_good ⊆ {22, 23, 24, 25, 28, 29, 30, 32, 33}; on those nine, C49 holds on every H-rejected one-Y term with 8 or 9
leaves [measured, §4.4].)
* **Why needed:** C49's R₀ form is false at the 13 bad states (§4.4). A twin pair with such σ would need another C47
  witness, e.g. a twin-rule (R_Y) visibility statement depending on its template, so the classification problem would
  come back. C57 is needed by route T **as stated**. Together with C49 on Σ_good it is sufficient for C47 on irreducible
  pairs; it is not necessary: what is necessary is C47 for pairs at bad σ, which an R_Y / template witness could still
  supply.
* **Where the bad states come from** [checked in Python, table read from `HnfAut.lean`]: σ = st(`S a b`) =
  d(d(0, st a), st b) lies in the bad set only for st a ∈ {0, 1, 2, 3, 4, 5, 6, 11, 13} (this list matches the 13-state
  bad set exactly): σ ∈ {6, 11, 13} need st a = 0; 9, 14, 16, 17 need st a = 1; 8 needs st a ∈ {1, 3}; 10 needs
  st a ∈ {1, 3, 4, 5}; 18, 20 need st a = 2; 26 needs st a = 6; 31 needs st a ∈ {11, 13} and st b = 0.
* **Case analysis** [paper sketch, review — unreviewed; uses st-EQ (§4.2) and the free-atom twin law]. Table facts
  (reviewer's `tab.py`, BEKW table parsed from `HnfAut.lean`): the normal terms of states 0, 1, 2, 3, 4, 6, 11 are
  unique, namely `S`, `S S`, `S (S S)`, `S (S (S S))`, `S (S (S (S S)))`, `S S S`, `S S (S S)`; state 5 is exactly the
  unary towers of height ≥ 5; state 13 is exactly `S S c`; σ = 8 has exactly two normal realisers, whose first hnf
  components already differ, so σ = 8 carries no twin; σ = 16 has exactly one normal realiser, so it carries no twin
  (twin sides are distinct). Then:
  * σ ∈ {6, 11, 13}: a = S on both sides, so the sides are `S S bᵢ` and the pair is reducible by §4.3 step 4 (this is
    stronger than "forced reducible unless M = 4").
  * σ ∈ {9, 14, 17} (a = `S S`), σ ∈ {18, 20} (a = `S (S S)`), σ = 26 (a = `S S S`): the head chain of `S a bᵢ v`
    produces an hnf, or a v-headed term, with `bᵢ v` as an argument, so the twin law gives `b₁ v ↓ b₂ v` and the pair is
    a substitution of (b₁, b₂): reducible.
  * **Residual 1, σ = 10:** sides `S a₁ b₁` / `S a₂ b₂` with a₁, a₂ unary towers of **different** heights (states 1, 3,
    4, 5). Equal heights fall under the head-chain argument above.
  * **Residual 2, σ = 31:** st b = 0 forces b = S, so the sides are `S (S S cᵢ) S`. Such a pair is a twin iff
    (`S c₁ S`, `S c₂ S`) is a twin, and if (`S c₁ S`, `S c₂ S`) is an irreducible twin, the pair is irreducible. So
    **any irreducible free-atom twin of shape `S c S` with c ≠ S refutes C57's minimal form** and puts an irreducible
    pair at a state where C49 (R₀) provably fails.
  * Evidence on the residuals: none of the 58 irreducible pairs ≤ 19 leaves has shape `S c S` (reviewer's suffix check
    on R57's `irr.json`); no irreducible pair ≤ 19 leaves has σ = 10 or 31 [checked, R57 census]. Reducible census pairs
    do sit at σ = 10 and 31 (§4.4).
* **Tractability:** moderate to good. With the sketch, C57 on the bad states reduces to "no irreducible mixed-height
  tower twin at σ = 10" plus "no irreducible `S c S` twin". Both are concrete and cheap to probe (§5, Stage 512). C57
  does not say which of the nine candidate good states twins occupy; the minimal form {23, 24, 25} is stronger.
* **Best evidence:** σ ∈ {23, 24, 25} on all 58 irreducible pairs ≤ 19 leaves and on every member of Θ, Ω_k, K(V)
  [checked, R56 / R57]. Blind spot: 423,578 unnormalised arity-1 applications ≤ 19 leaves.
* **Counterexample shape:** an irreducible free-atom twin (`S c₁ S`, `S c₂ S`), c_i ≠ S (giving one at σ = 31), or an
  irreducible σ = 10 pair headed by unary towers of different heights.

### 3.3 C49 on Σ_irr (equivalently the root case of C56(b))

**Statement.** For σ ∈ {23, 24, 25} (or Σ_irr): every H-rejected one-hole context K has an R₀-reduct of K[y] with a
bare y at a SpineBottom address.
* **Tractability:** low to moderate. Neither a per-occurrence invariant (Proposition R) nor well-foundedness
  (Proposition R′) can carry it; the data support only an existential, item-distance-bounded form (C56(b), d ≤ 3–5).
  The observed local mechanisms (a head reduct `S S Y A B` puts y at the head two steps later; hnf components peel
  down to y) are not yet general.
* **Best evidence:** exhaustive σ = 24 ≤ 12 leaves (13 partly); σ ∈ {23, 24, 25} on the 953 H-rejected §38 rows and on
  all 13,820 H-rejected one-Y terms with 10 leaves (13 by hv2fix routes) [measured]; §4.4 here adds N = 8, 9 at every
  A2 state (holds at the nine candidate good states [measured]; fails at the other 13 [checked in Python, exhaustive]).
* **Counterexample shape:** an H-rejected context whose every unapplied y rides in bottom items or under y-headed,
  non-34 prefixes forever, with no `node` route: an R′-type infinite descent in which, unlike R′, no node peels to a
  bare y.

### 3.4 rh-EQ (the remaining half of C52)

**Statement.** Every irreducible arity-1 twin pair has rh τ₁ = rh τ₂.
* **Tractability:** unclear; it is not a conversion invariant (§4.5). A sub-spine reduction may remove most of it.
* **Best evidence:** all 1,613 pairs ≤ 19 / 18 leaves; every member of Θ, Ω_k, K(V) (rh = 2 + rh Y, resp. 2)
  [checked].
* **Counterexample shape:** e.g. τ₂ = S c τ₁ with τ₁ v ~ c v (τ₁ v), a convertibility-level self-embedding (C31
  territory); more generally twins whose right paths have different lengths.
* **Escape hatch:** rh enters only through `node` tokens on spines that end in a hole. If C49 is restated with such
  tokens forbidden (they are absent from all C48 census routes; their frequency in C49 routes is unmeasured), rh-EQ
  drops out.

### 3.5 MH (C53), with Lemma P's unchecked step

**Statement.** Multi-hole, possibly heterogeneous, H-rejected contexts outside P_Z expose.
* **Tractability:** probably a proof gap more than a falsity. Its first concrete piece is the token-level multi-hole
  form of R52 §2.2 (Lemma P's unchecked step), which is local and writable.
* **Best evidence:** thin (4,000 contexts, R50); heterogeneous fillings never tested. With infinitely many twin
  classes, heterogeneous fillings cannot be avoided by choosing one class.
* **Counterexample shape:** `Z S Y`-type contexts (P1, P2, P4) where only a chain through a uniform filling separates.

### 3.6 Q10 (only if C44′ is not stated over partial signatures)

Low risk (13.4 M terms ≤ 16 + 100 k random) and avoidable; kept for completeness.

### 3.7 Honest overall assessment

* What got **smaller** since R53: EQ is half proved; twin-rule irrelevance is proved for every irreducible free-atom
  twin pair; σ-confinement on the 13 bad states is reduced to two concrete residuals (review sketch, §3.2); the
  joinable side and the P / P\*A side are generic; C48's failure must be a descent (Theorem H); C56 gives C49 a
  concrete inductive shape.
* What got **sharper**: the twin phenomenon is open-ended (C55 refuted), so any proof must be per pair; σ-confinement
  is now a separate statement, needed by route T as stated (with C49 on Σ_good it suffices for C47; it is not necessary,
  since an R_Y / template witness could also give C47 at a bad σ); C49 (R₀) is false at 13 of the 22 A2 states; C49 cannot be proved by well-founded
  descent.
* What did **not** move: C44′. It is still vacuous and still the single statement on which the whole route stands or
  falls. The minimal open set is five statements plus a paper gap; none has a proof idea at the level of C44′ itself.

---

## 4. Can the twin phenomenon be handled uniformly?

### 4.1 Where the pair enters the route

In the kernel the pair enters only through:
1. `TwinPair.app : ∀ v, Joinable (τ₁ v) (τ₂ v)` (arity 1), used by (T2);
2. `twinCheck N` (the template's M-evaluation equals `Y x`'s), used by (T0); a template N exists only under the
   free-atom twin law (R56), not under `TwinPair` alone;
3. `Cls ρ σ` (K-free, anchored, rh, st), used by `not_joinable_of_XE` / `not_joinable_of_inPStarA`, i.e. EQ;
4. the state σ, which fixes which `na` / `nf` / `node` tokens exist above an applied y (C49(σ)).

H itself (`CertAut.Hacc`, M-automaton with hole = 1) is pair-independent. So a **uniform** treatment means: prove 3 from 1
and 2 from the free-atom twin law for every pair, and make 4 a finite list. §4.2 does 3 for st, §4.3 does 2, §4.4 shows 4 cannot be avoided,
§4.5 discusses 3 for rh.

### 4.2 st-EQ is forced by the twin law [paper, R58 + table check]

**Lemma E-st.** Let (τ₁, τ₂) be a `TwinPair` (K-free, normal, distinct, `∀ v, Joinable (τ₁ v) (τ₂ v)`). Then
`st τ₁ = st τ₂`.

*Proof.* For each state s < 35 choose a closed K-free S-term v_s with `st v_s = s` (the closure of {st S} under the
table is all 35 states [checked in Python, R57 review; re-checked here]). `st (τ_i v_s) = d (st τ_i) s`
(definition of `HnfAut.st`), and `st_conv` [kernel] on the joinable K-free pair (τ₁ v_s, τ₂ v_s) gives
`d (st τ₁) s = d (st τ₂) s` for all s. In the BEKW table (`HnfAut.tab`) the only two distinct states with equal rows
are 23 and 34 (row 23 = row 34 = constant 34) [checked in Python, `eqrows.py`, table read from `HnfAut.lean` and
confirmed equal to `bekw_lean.json`]. `SpineHole.st_ne_34_of_normal` [kernel] (K-free normal ⇒ st ≠ 34) excludes 34. ∎

* Kernel port: a `decide` over the 35 × 35 table (row-injectivity outside {23, 34}) plus 35 explicit realisers; small.
* **Arity 2 does not have this property**: the 2-row classes are {8, 29, 32}, {9, 22}, {10, 23, 24, 25, 33, 34}
  [checked], so an arity-2-only twin pair could in principle have st 23 vs 24. This is one more reason to keep AR
  (arity collapse) in C44′.
* So C52 reduces to **rh-EQ** for arity-1 pairs, and R56's route through C55 is not needed for st at all.

### 4.3 Twin-rule irrelevance for every irreducible arity-1 free-atom twin pair [paper, R58 + table check]

**Lemma TC.** Let (τ₁, τ₂) be closed, K-free, normal, distinct, with a common reduct N[a] of τ₁ a and τ₂ a for a free
atom a (R56's twin law). If the pair is not of the form (`S S b₁`, `S S b₂`), then `twinCheck N` holds, hence
`YCertified N C ↔ Certified C ↔ Hacc C` for every C (`ycertified_iff_certified`, `ycertified_iff_Hacc` [kernel]). (The
hypothesis is R56's free-atom twin law, weakened from a common normal form to a common reduct (`Free.TwinAt 1`);
`C43P.TwinPair` only gives joinability for closed v, which yields equal M-rows on the closed M-values but neither a
template N nor steps 1 and 4 below, which need an atom that stays inert. Every R56 twin pair satisfies the hypothesis.)

*Proof.*
1. Every arity-1 twin side is a normal `S a b`: `S a v` is normal, and a computed one-argument hnf is impossible
   (`HeadStep.not_app_S`, `HeadSteps.hnf_shape` [kernel]: a computed hnf is `S p (y p)`), so neither side can be S or
   `S a` [paper, as R53 §1.3]. This uses a *free* atom, and for general a it relies on standardisation (a term with an
   hnf reaches one by head steps; standard, not in the kernel) and on "an application never reduces to an atom".
2. M (CertAut's 40-state quotient) is a model of the S rule at all 40 values (`SAlg.model M_check` [kernel]), so S-steps
   preserve `mvalAt m` for every hole value m. From τ_i □ ⟶* N: `mvalAt m N = M.d (mval τ_i) m` for all m < 40.
   Hence `twinCheck N` ⇔ row(mval τ_i) = row(1), and rows of mval τ₁ and mval τ₂ coincide.
3. Table facts [checked in Python, `mtwin.py`, M read from `m_lean.json` = CertAut]: the M-values of closed terms are
   {0, 2, 4, 6, 7, 9, 10, 11}; 0 is produced by no application of closed values, so M(a) = 0 iff a = S;
   M(S a b) = 4 whenever M(a) ≠ 0; M(S S b) ∈ {4, 7, 9, 10}; rows of 4, 7, 9, 10 are pairwise distinct; row(4) = row(1)
   (`d1_eq_d4` [kernel]).
4. If neither side is `S S _`, both have M = 4 and `twinCheck N` holds. If exactly one side is `S S b₁`, the rows must
   agree, so M(S S b₁) = 4 and `twinCheck N` holds. If both are `S S b_i`, then the free-atom law gives
   `S a (b₁ a) ↓ S a (b₂ a)`, hence `b₁ a ↓ b₂ a` (reduction stays inside the arguments of an `S`-headed two-argument
   hnf), so the pair is the substitution `S S □` of the smaller free-atom twin (b₁, b₂): reducible. ∎

* Corroboration: M = 4 on both sides of all 1,244 arity-1 pairs found (all 1,613 pairs: arity-2 sides have M = 7), and
  on Θ, every Ω_k (k ≤ 7) and K(V) for all closed parameter M-values [checked in Python].
* Consequence: C42 ≡ C43 for every irreducible arity-1 free-atom twin pair, so "H-rejected ⇒ non-joinable" is the right
  statement for every such pair; there is no hidden per-pair automaton H_N. Before this, a pair failing `twinCheck`
  could have had R_Y-certified, H-rejected contexts, which join (the twin rule is a real reduction of the fillings),
  and C43 / C47 would have been false for it.
* Kernel port: `twinCheck_of_mval4` from `mval_subst` + a `decide` over the M table; the free-atom twin law needs the
  `GT` machinery of `TwinKappa` (or the template as a `Ctx` with an S-step chain, as in `Certify`), plus a
  FreeTwin → TwinPair bridge so that the generic (T2) / (T3) layer, stated for `TwinPair`, applies to the same pairs.
  Small.

### 4.4 σ cannot be made uniform: C49 (R₀) is false at 13 A2 states [checked in Python, exhaustive on finite R₀ graphs; measured elsewhere]

C49(σ) is a twin-free statement (a one-hole context, an inert atom y of BEKW value σ), so the hope was "C49 for all
σ ∈ A2" (22 states, those of normal `S a b`), with no need to know which σ twins realise. I ran stage508's H-pruned
descent explorer `descH.run_one` (R57; read-only import; caps 30 levels, 1,500 nodes, 5 s per term) on **every
H-rejected one-Y term with 8 leaves (1,032) and 9 leaves (3,756)**, at every state σ (`c49all.py`).

| σ | 8 leaves: visible / 1,032 | 9 leaves: visible / 3,756 | row of σ (closed y applied) |
|---|---|---|---|
| 0–5 (not in A2) | 941–943 | — | never 34 |
| 6, 11, 13 | 970 | 3,492 | never 34 |
| 8, 9, 10, 17, 20 | 999 | 3,608 | never 34 |
| 14, 16, 18 | 972 / 999 / 978 | 3,500 / 3,608 / 3,529 | never 34 |
| 26, 31 | 1,012 | 3,676 / 3,676 | 34 except 6 columns; 2-args: 35 non-34 |
| **22, 23, 24, 25, 28, 29, 30, 32, 33** | **1,032** | **3,756** (3,755 + 1 capped, visible by hv2fix) | 34 except ≤ 6 columns |

(σ = 24 at 8 leaves reproduces R56 §1.3(b)'s "all 1,032 H-rejected visible".) Visible counts are lower bounds on
visibility; the unresolved counts (1,032 or 3,756 minus visible) are upper bounds on failures. At the bad states the
unresolved terms are **dead ends** of the explorer (an H-rejected node, completely expanded, no H-rejected child), not
caps.

**The dead ends are exhaustive failures** [checked in Python, exhaustive on finite R₀ graphs; reviewer's own reducer
`cex.py` / `dead.py`, independent of descH, re-run for this revision]. Every unresolved term listed in `t8_all.jsonl`
and `t9_A2.jsonl` (20 per σ) has a **finite** R₀-reduction graph (3–6 terms), so a token search over that graph decides
C49 for it. At every σ ∈ {6, 8, 9, 10, 16, 17, 20}, at 8 and at 9 leaves, 19 of the 20 listed terms have no bare-y
address in any R₀-reduct; the 20th is `S S S y (S S S S)` (resp. its 9-leaf analogue), visible by `hv2fix` (route
`[node, s1, Y]` after a node-first reduction inside the bottom argument, which descH's sub-search misses). At σ = 26
all 20 have none. So the unresolved terms at the bad states are genuine C49 failures, not semi-decision negatives.
(R56's independent search `hv2fix`, budget 20,000, agrees: it finds a route for exactly the one term per σ ≠ 26, 31
and none of the others.)

**Two explicit C49 counterexamples covering the 13 bad states.**

*K* = `S (S (S S S □ S S))` (8 leaves, `mval` 8, H-rejected: `rlib.hacc` = false) [paper, R58, by hand; confirmed by
the reviewer's exhaustive token search and re-run here]. The R₀-reduction graph of K[y] has exactly three terms,
`S (S (S S S y S S))` ⟶ `S (S (S y (S y) S S))` ⟶ `S (S (y S (S y S) S))` (the last is R₀-normal: y is inert). The
tokens `sc`, `sc` lead to the inner term w (resp. its two predecessors), which is not an hnf. In each of the three,
the unapplied y (in `S y S`, resp. as an argument) is reachable neither by `na` / `nf` (no spine prefix is in state 34:
the proper prefixes are normal `S`-forms, `S y (S y)` and `y`, `y S`, of states ≠ 34, and the longest proper prefix
has state st(`y S (S y S)`) = d(d(σ, 0), d(d(0, σ), 0)) in all three, by the model identity), nor by `node` (the
bottom leaf is S, but the head of the first spine node is that same longest prefix, not `S`, `S u` or state 34, so the
anchored segment is empty at every level). The applied y at the head of w is not bare. Everything therefore hinges on
the single condition d(d(σ, 0), d(d(0, σ), 0)) ≠ 34 (it implies d(σ, 0) ≠ 34, because row 34 is constant 34), which
holds among the 22 A2 states exactly for **σ ∈ {6, 11, 13, 14, 18, 26, 31}** [checked in Python]. At σ = 24 the same
K is visible (`[sc, sc, nf*, node, s1, Y]`, hv2fix), because d(24, 0) = 23 and row 23 is constant 34.

*K₂* = `S (S (S (S S) S □ S))` (8 leaves, `mval` 8, H-rejected) [checked in Python, exhaustive; found by the reviewer,
re-run here]. The R₀-reduction graph of K₂[y] is exactly the five terms `S (S (S (S S) S y S))`,
`S (S (S S y (S y) S))`, `S (S (S (S y) (y (S y)) S))`, `S (S (S y S (y (S y) S)))`,
`S (S (y (y (S y) S) (S (y (S y) S))))`, and none has a bare-y address at **σ ∈ {6, 8, 9, 10, 11, 13, 14, 16, 17, 18,
20}**. (Sketch: every prefix that would open an `nf` / `na` route, e.g. `S y S`, `y (y (S y) S)`, or `y (S y)` as a
spine head, has a state ≠ 34 at those σ, whose rows never contain 34.)

So **C49 (R₀) fails at all A2 states except {22, 23, 24, 25, 28, 29, 30, 32, 33}**: at
σ ∈ {6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 26, 31} (13 states) by K or K₂ [checked in Python, exhaustive on finite
R₀ graphs]. On the other nine it holds on every H-rejected one-Y term with 8 or 9 leaves [measured; explorer + hv2fix,
§4.6].

Consequence for the statement of C47 per σ: reducible arity-1 pairs in R57's census (`out/pairs/pairs.json`) sit at
bad states, at σ = 10 (69 pairs), 13 (178; e.g. `S S P1`), 17 (9), 20 (28) and 31 (46). "C49(σ_pair) ⇒ C47(pair)"
must therefore be applied to irreducible pairs only; a reducible pair is handled by composing contexts down to its
irreducible components (R56 §3.3 already states it so), never through its own σ.

**Reading.**
* C49 (R₀) is **σ-dependent in an essential way**. For σ whose row avoids 34, a closed y applied to anything is not
  certified hnf-free (that it actually has an hnf would need Q10), and R₀ treats y as stuck where a real filler τ would
  compute. For such σ the right statement is R_Y visibility (y x ⟶ N[x]), which depends on the pair's template N. That
  reintroduces the classification problem.
* These failures are **not counterexamples** to C43, C47 or AC: no irreducible twin with such σ is known, and C49 is
  needed only on Σ_irr. They show that **σ-confinement (C57) is a separate requirement of route T as stated**, which
  C55 used to supply. If an irreducible pair with a bad σ existed, K or K₂ would be an H-rejected context for it with no
  R₀ exposure; C43 would then need an R_Y (template) witness or would fail for that pair.
* Shape of the good set (two clauses, both needed): among the A2 states, the good states are exactly those whose
  one-argument row is 34 except at ≤ 6 columns **and** whose two-argument row is almost all 34. The first clause alone
  also admits 26 and 31 (exactly 6 non-34 columns each), which fail because their two-argument row is not [checked].
* The bad σ arise only from first arguments a with st(a) ∈ {0, 1, 2, 3, 4, 5, 6, 11, 13} (a = S, the unary towers,
  `S S S`, `S S c`), which matches the 13-state bad set exactly (§3.2) [checked in Python]. This is the handle for C57;
  the review's case analysis (§3.2) disposes of every bad state except σ = 10 with mixed tower heights and σ = 31
  (`S c S` twins) [paper sketch, review — unreviewed].

### 4.5 rh-EQ: why the twin law cannot give it, and a partial reduction [paper, R58 sketch]

* In every situation where the twin law is used, the filler sits *applied* (τ v), so its own right spine is a head,
  not part of any right spine: rh τ is invisible to `st`, to M and to joinability of applications. rh is not even a
  conversion invariant (it is non-decreasing, +1 per right-spine contraction, R55 §4.4). So no argument of the kind in
  §4.2 can give rh-EQ.
* Where rh matters: `node` tokens on a spine whose bottom is the hole (C49's "leaf y is a hit", `XE` with `Cls ρ σ`).
  Sketch: if rh τ₁ < rh τ₂, the address `node (h + rh τ₁)` extracts τ₁ on side 1 and, for the bottom hit (h = 0), the
  node of τ₂'s own spine at height rh τ₁ on side 2: a normal, anchored, K-free proper subterm of τ₂. If it differs from
  τ₁, `not_joinable_of_extract` [kernel] separates anyway. So rh-EQ can fail harmlessly except when τ₁ is literally
  the lower spine segment of τ₂, e.g. τ₂ = `S c τ₁`, whose twin law reads `τ₁ v ~ c v (τ₁ v)` (a convertibility-level
  self-embedding; C31 territory). For node tokens at h ≥ 1 the sketch does not apply. [paper, R58 sketch; not checked]
* Recommendation: measure how often C49 routes use `node` tokens on y-ended spines (§5, Stage 511). If never in the
  censuses, restate C49 without them and drop rh-EQ.

### 4.6 Light computations of this report

All laptop, `PYTHONDONTWRITEBYTECODE=1`, scratch
`/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/s510/`:
* `eqrows.py`: BEKW row classes at arity 1 and 2; table cross-checked against `HnfAut.lean` (equal); < 1 s.
* `mtwin.py` (+ inline checks): M-values of all 1,613 pairs of R57's `out/pairs/pairs.json`; M over Θ, Ω_0…Ω_7, K(V) for
  all closed parameter M-values; M-table facts of §4.3; < 5 s.
* `c49all.py`: §4.4; N = 8 for σ = 0…33 in 93 s (peak 27 MB); N = 9 for the 22 A2 states in 564 s (peak 158 MB;
  `t9_A2.jsonl`, `t9_A2.log`); `an9.py` (hv2fix cross-check of the listed unresolved terms).
* Review and this revision (laptop, < 100 MB, < 1 min): the reviewer's `cex.py` / `dead.py` (own R₀ reducer and token
  search, `.../scratchpad/s463/r58/`) re-run on K, K₂ and on every listed unresolved term of `t8_all.jsonl` and
  `t9_A2.jsonl` (all R₀ graphs finite, 3–6 terms); `rlib.mval` / `rlib.hacc` on K, K₂ (8, rejected); the arity-1 σ
  counts of `pairs.json`; the st(a) → σ map of §3.2 from the reviewer's `tab.py`.

**N = 9 detail** (`an9.py`, hv2fix budget 20,000 on the listed unresolved terms). At the "never 34" states and at 26, 31
every unresolved term is an explorer dead end (no time cap); hv2fix finds a route for exactly one of the 20 listed per
σ (again `S S S y (S S S S)`-type node-first routes; none at 26, 31), and the exhaustive search of the review shows the
other 19 (20 at 26) are genuine failures (§4.4). At the good states the single unresolved term is
`S S S (S (S (S S y))) S`, time-capped (203 open nodes), and hv2fix finds `[nf*, node, s1, sc, sc, s2, Y]` at every one
of them. So on every H-rejected one-Y term with 8 or 9 leaves, **C49 holds at σ ∈ {22, 23, 24, 25, 28, 29, 30, 32,
33}** [measured; explorer + hv2fix, both sound on paper], and the visible counts at the other A2 states are identical
within the groups of the table (they depend on σ only through which prefixes reach state 34). Wherever the R₀ graph
of a term is finite, the count can be made exact by exhaustive token search, which is better than a larger explorer
run (§5, Stage 512).

---

## 5. Ranked recommendation for the next stages

### 1. Stage 511 (kernel, small; highest certainty): `TwinEQ.lean`, the generic twin layer

Deliverables:
* `TwinPair.st_eq : TwinPair τ₁ τ₂ → st τ₁ = st τ₂` (§4.2: row-injectivity of `HnfAut.tab` outside {23, 34} by
  `decide`, 35 explicit realisers, `st_conv`, `st_ne_34_of_normal`).
* Variants of `SpineHole.not_joinable_of_inPStarA` and `SpineHole.joinable_iff_Hacc_on'` (the st-carrying lemmas)
  with the `st` hypotheses removed, only `rh τ₁ = rh τ₂` left. (`C43P.joinable_iff_Hacc_on` already has no st
  hypothesis.)
* A **FreeTwin → TwinPair bridge**: a free-atom twin pair (`TwinKappa.Free.NfTwin1` or `Free.TwinAt 1` on the
  `C45.GT` copies of K-free, normal, distinct τ₁, τ₂) is a `C43P.TwinPair`, by substituting the atom (the `ev_steps`
  mechanism). Without it `twinCheck_of_twin` has a hypothesis the generic `TwinPair` layer cannot supply.
* `twinCheck_of_twin`: for a free-atom twin pair with template N (τ_i □ ⟶* N by Ctx S-steps) and sides not both
  `S S _`, `twinCheck N` (§4.3, M-table facts by `decide`); hence `ycertified_iff_certified` for every such pair.
  Instances: Θ, Ω_k, K(V) for pure-S parameters.
* The long-pending R53 items: address lift and `decidable_of_AC`.
* Optional: the §4.4 contexts K = `S (S (S S S □ S S))` and K₂ = `S (S (S (S S) S □ S))` as a kernel `not_C49` at the
  13 bad states (R₀ graphs of three and five terms; needs C49 transcribed over `GT` with a σ-valued atom).

Success criterion: all pinned in `Audit.lean` within [propext, Quot.sound]; a Python twin reproducing the table facts
with a mutation test (perturb one table entry ⇒ the check fails).

### 2. Stage 512 (paper + light compute): σ-confinement C57 on the bad states, and the rh escape hatch

Σ_good is already pinned to ⊆ 9 states (§4.4), and the review's case analysis (§3.2) reduces C57 on the 13 bad states
to two residuals. Deliverables:
* (i) The §3.2 case analysis written out and reviewed: the table facts (unique normal realisers of states 0, 1, 2, 3, 4,
  6, 11; state 5 = towers of height ≥ 5; state 13 = `S S c`; σ = 8, 16 carry no twin) by `decide`-style table checks,
  and the head-chain argument for σ ∈ {9, 14, 17, 18, 20, 26}.
* (ii) A cheap targeted search (laptop) for the two residuals: irreducible free-atom twins of shape (`S c₁ S`,
  `S c₂ S`), c_i ≠ S, and pairs at σ = 10 headed by unary towers of different heights; report irreducible hits.
* The `node`-on-y-ended-spine frequency in C49 routes (descH / hv2fix on the R57 populations); if zero, restate C49
  without those tokens and record rh-EQ as unnecessary.
* Optionally, C49 (R₀) at N = 10 on the nine candidate good states only, exact wherever the R₀ graph is finite
  (exhaustive token search), the explorer elsewhere.

Success criterion: C57 on the bad states proved [paper, reviewed] modulo, or together with, the two residual searches;
or a confirmed irreducible twin at a bad σ (σ = 10 mixed towers or an `S c S` twin) together with its C49 profile; and
a definite yes / no on dropping rh-EQ.

### 3. Stage 513 (theory, harder): the C49 core on Σ_irr, and MH's first step

Deliverables:
* The multi-hole form of R52 §2.2 written out (Lemma P's unchecked step), then a kernel plan for it.
* A proof attempt of C56(b) at σ = 23 first (row 23 is constant 34, so every applied y starts a state-34 prefix and its
  arguments are items: the cleanest case), using the two local mechanisms of R57 §2.2.
* A heterogeneous multi-hole census (2–3 holes ≤ 12 leaves, fillings from P1–P4 and κ) for MH.

Success criterion: C56(b) at σ = 23 proved [paper, reviewed], or a candidate H-rejected σ = 23 context with no address
within generous caps; and an MH census with a count of rows separated only through uniform fillings.

**Not recommended now:** more twin-family kernel files (the families are instances of the generic layer and cover
nothing complete); more stratum rules for C47 (R53 §4.1 still applies); the 19-leaf slice for C44 (expensive, and it
cannot reach C₀[P1]'s 20 leaves; it would extend a vacuous region).

**Candour.** Stages 511–512 can plausibly close EQ-st, twin-rule irrelevance and σ-confinement, which would make the
twin layer of route T fully uniform except rh. None of this touches C44′, which remains a completeness conjecture of
the same order as the original problem; the route's value is that everything around C44′ is now concrete.

---

## 6. Files

* This report: `docs/rta97-r58-synthesis-2026-12-13.md` (committed in Stage 510 with the review fixes).
* Scratch (laptop): `.../scratchpad/s510/eqrows.py`, `mtwin.py`, `c49all.py`, `an9.py`, outputs `t8_24.jsonl`, `t8_all.jsonl`,
  `t9_A2.jsonl`, `t9_A2.log`. Imports read-only from `probes/prototypes/stage508/` (`rlib.py`, `desc.py`, `descH.py`,
  `bekw_lean.json`, `m_lean.json`, `out/pairs/pairs.json`). Reviewer scripts: `.../scratchpad/s463/r58/` (`tab.py`,
  `m.py`, `rows.py`, `mchk.py`, `k.py`, `cex.py`, `dead.py`). No process left running.

---

## Review note (2026-12-13)

Independent adversarial review (reviewer's own code, `scratchpad/s463/r58/`: `tab.py` (BEKW table parsed directly from
`HnfAut.lean`), `m.py` (M rows parsed directly from `CertAut.lean`), `rows.py`, `mchk.py`, `k.py`, `cex.py` (own R₀
reducer and SpineBottom token search), `dead.py`; laptop, < 100 MB; R58's scratch scripts and `bekw_lean.json` /
`m_lean.json` not used, except one re-run of `mtwin.py`): **0 blocking, 3 major, 9 minor, all applied.** Verdicts:
**st-EQ (§4.2) stands** (closure of {0} under d is all 35 states, so the rows must agree on all 35 columns; only rows 23
and 34 coincide; arity-2 classes reproduced). **C42 ≡ C43 (§4.3) stands under R56's free-atom twin law** (M = 4 by a
finite table argument; closed M-values {0, 2, 4, 6, 7, 9, 10, 11}; `twinCheck` as in `C43PTwin.lean:34`; `mtwin.py`
corroboration reproduced). **The C49 counterexample K stands** (own reducer: R₀ graph of exactly the three terms,
`mval` 8, H-rejected, no bare-y address exactly at the seven states), but "seven states" was an undercount. Every cited
kernel name exists; "C55's refutation breaks no kernel link" is correct (`C55` occurs only as a `def` in
`TwinKappa.lean`). Applied:
* **M1** (C49 (R₀) fails at 13 A2 states, not 7; the six "explorer dead end" states are exhaustive failures on finite
  R₀ graphs; second witness K₂ = `S (S (S (S S) S □ S))`): §0, §1.2, §1.3, the C49 and C57 rows of §2, §3.2, §3.3, §3.7,
  §4.4 (heading, new "exhaustive failures" paragraph, K₂, the 13-state conclusion, the reducible census pairs at σ = 10,
  13, 17, 20, 31 with counts 69 / 178 / 9 / 28 / 46), §4.6 and Stage 511 / 512. Σ_good ⊆ the nine states is now derived
  from the exhaustive failures, not from [measured] dead ends, and the st(a) list {0, 1, 2, 3, 4, 5, 6, 11, 13} now
  matches the 13-state bad set (re-checked: the st(a) → σ map in §3.2). The reviewer's `cex.py` / `dead.py` were re-run
  for this revision on K, K₂ and all listed unresolved terms (19 / 20 invisible at σ ∈ {6, 8, 9, 10, 16, 17, 20}, 20 / 20
  at 26, at 8 and 9 leaves); K, K₂ H-rejected by `rlib.hacc`; the `pairs.json` σ counts re-counted.
* **M2** (§4.3 uses the free-atom twin law, while the chain, ledger and C44′ were stated for `TwinPair`): a "Twin notions"
  paragraph under Labels (free-atom twin pair = R56's `Free.NfTwin1`; it implies `TwinPair` by substitution; §4.3 needs
  only a common reduct); "free-atom" carried through §0, the chain (S3), (T0) and (T2), §1.3, the C42 / C44 / C57 / AR
  rows, §3.1 (C44′), §3.2 (C57), §4.1, §4.3 (statement, step 1, step 4, kernel port); Stage 511 gains a
  FreeTwin → TwinPair bridge as a deliverable.
* **M3** (C57 under-analysed): the reviewer's case analysis is included in §3.2 as [paper sketch, review — unreviewed]
  (table facts; σ ∈ {6, 11, 13} by §4.3 step 4; σ ∈ {9, 14, 17, 18, 20, 26} by the head chain; σ = 8, 16 carry no
  twin), with the two residuals σ = 10 (towers of different heights) and σ = 31 (`S (S S cᵢ) S` ⇔ `S cᵢ S` twins; any
  irreducible `S c S` twin with c ≠ S refutes C57's minimal form); also in §0, §1.2, the C57 row and §4.4 "Reading".
  Stage 512 re-scoped: (i) the case analysis, (ii) a cheap targeted search for irreducible `S c S` twins and mixed-height
  σ = 10 tower pairs, replacing the σ-pre-filtered tw19 search on lefford.
* Minors: m1 (the redundant condition d(σ, 0) ≠ 34 dropped; single condition stated, §4.4); m2 ("has an hnf" →
  "not certified hnf-free; an hnf would need Q10", §4.4 Reading); m3 (σ-confinement "necessary" → "needed by route T as
  stated", sufficient not necessary: §0, §3.2, §3.7, §4.4); m4 (Stage 511 names `SpineHole.not_joinable_of_inPStarA` and
  `SpineHole.joinable_iff_Hacc_on'` as the st-carrying targets, noting `C43P.joinable_iff_Hacc_on` has no st
  hypothesis); m5 (`SpineHole.st_ne_34_of_normal` cited with its namespace, §4.2); m6 ("upper bounds on failures" →
  unresolved counts are upper bounds on failures, visible counts lower bounds on visibility, §4.4); m7 (the good-state
  characterisation needs both clauses; 26 and 31 also have exactly 6 non-34 columns, §4.4); m8 (§4.3 step 1 cites
  `HeadStep.not_app_S`, `HeadSteps.hnf_shape` and standardisation, which is not in the kernel); m9 (C57 numbering is
  free; registered as "New: C57" after the ledger and in notes §103; no change needed beyond the M1 count).
* Not re-checked independently by the R58 author: the reviewer's table facts behind the §3.2 case analysis (unique
  realisers, state 5, state 13, σ = 8 and 16) and the head-chain argument; they stay [paper sketch, review — unreviewed].
