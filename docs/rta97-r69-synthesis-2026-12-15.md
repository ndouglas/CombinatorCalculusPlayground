# R69: the decidability architecture after ¬C61. The chain and route T restated, a recomputed minimal open set, and the blocked conveyor members: a pair-product certificate (PP; soundness [paper, R69, reviewed once — reviewer could not break it]) shows all 40 blocked (member, pair) instances non-joinable [checked in Python, three implementations], and puts C72 against AC modulo Proposition T (a sketch with four gaps); C73 (PP-completeness) for non-nested twin pairs, nested pairs an open item (NN) (Stage 531, synthesis; reviewed once, §7)

**Scope.** Synthesis, the first since R58 (Stage 510). Reads R53 and R58 (format and labels), `docs/pure-s-verdict.md`,
`docs/rta97-notes.md` §§103–123, the recons R59–R68 where needed, STATUS.md, and the kernel files
`Universality/{AddressAC, C45, C43PTwin, TwinEQ, TwinBad, TwinFinalHit, TwinOmega, TwinTowers, TwinRoute, TwinRouteH,
TwinElim, TwinMH, TwinMHTheta, TwinGK, TwinInvariant, TwinInvariantSep, TwinInvariantObstr, TwinInvariantObstrCerts}.lean`.
Every kernel name cited was grep-checked in the source (§6). Light computation on the laptop only, one job at a time
under `memguard.sh 12000`, `PYTHONDONTWRITEBYTECODE=1`; lefford not used. Code and every artefact a claim depends on:
`probes/prototypes/stage531/` (untracked; §6). Reviewed once (§7); the reviewer's independent checker (`mypp.py`), scripts
and outputs are kept untracked in `probes/prototypes/stage531/review_r69/`. Nothing new in Lean.

**Labels** (as R58).
* [kernel]: a named Lean theorem, axioms ⊆ {propext, Quot.sound}. [kernel per instance / per certificate]: a
  `decide +kernel` instance of a kernel theorem.
* [paper, reviewed] / [paper, Rnn, reviewed once]: argued in a recon and adversarially reviewed.
* **[paper, R69]**: argued here for the first time. **[paper, R69, reviewed once — reviewer could not break it]**:
  Lemma L, Lemma J and Proposition PP, attacked point by point by the Stage 531 review (§7); the review's focus was PP,
  so other [paper, R69] items were read but not attacked. **[paper sketch, R69]**: a sketch with named gaps.
* [checked in Python]: a finite computation with an exact per-item check ("exact": complete finite check).
  **[checked in Python, three implementations]**: `pp.py` and the reviewer's `mypp.py` (written from this report's
  definitions only; own parser, runs, (M), (C), (Y) and R saturation) on every saved automaton, plus `pp2.py` (R only,
  on 93 of them); all verdicts agree. [checked in Python, reviewer]: the reviewer's own computation (`review_r69/`).
* [measured]: a capped search; a negative says nothing beyond its caps.
* [conjecture]; heuristic.

**Notation.** Terms over {S, y}; P₁ = `S (S (S S)) (S (S S)) (S S)` (the conveyor); the four kernel twin pairs P1 = T(S),
P2 = T(S S) (σ = 24), P3 = V(S) (σ = 23), P4 = U(S) (σ = 25) (`TwinFamilies`); Σ_good = {22, 23, 24, 25, 28, 29, 30, 32,
33} (`TwinElim.goodStates`). A *twin pair* in route T means R56's free-atom twin pair (`TwinEQ.FreeTwin` /
`TwinKappa.Free.NfTwin1`); it is a `C43P.TwinPair` (`FreeTwin.twinPair` [kernel]). **Blocked** (R68 §1.4): C[y] has a
tree automaton over {S, y, app} with (M) C[y] ∈ L(root), (C) closure under S-steps, (Y) the y-rule for both twin sides,
(N) no route value at the root at σ = st(pair); `TwinObstr.obstrOK` is its kernel checker.

---

## 0. Verdict in one paragraph

Since R58 the kernel absorbed most of what R58 called the "uniform twin layer" (st-EQ, C42 ≡ C43 per pair, rh-SUF for
R56 pairs, C58, the address lift and `decidable_of_AC`, σ-persistence, Lemma E, the Gross–Knuth form of C61) and then lost
the one-hole visibility core: **C61 is refuted in the kernel** (`TwinInvCerts.c61_false`, three N = 14 conveyor terms), and
its replacement C71(a) / C71(b′) / C72 left the minimal open set as large as before. This report restates the chain
(§1), recomputes the ledger and the open set (§2–§3), and on Task 3 finds something new. **A raw (never yet applied) copy
of a twin side is normal and inert, and the y-rule automata of R68 already over-approximate where such copies can sit.
Aligning the two sides of a hypothetical common reduct position by position gives a sound pair-product certificate (PP)
for non-joinability** that needs neither routes, nor (N), nor σ ∈ Σ_good, nor rh-SUF [paper, R69, reviewed once —
reviewer could not break it]. It is R68's
frozen-difference scheme with R68's failing hypothesis ("y never applied") replaced by the y-rule. On **all 40 blocked
(member, pair) instances PP holds** (the 5 kernel-blocked ones and the other 35, regenerated and now saved) [checked in
Python, exact, three implementations]; **so C72 holds on all 40 modulo PP** (§4.3; soundness [paper, R69, reviewed once
— reviewer could not break it]). PP also holds on all 60 random H-rejected one-Y contexts tested (N = 5–10; where both
fillings normalise, 33 / 33, the normal forms differ) and on all 28 (undecided N = 16 term, pair) instances where C71(a)
itself is stuck. **The H-accepted controls cannot detect a PP bug** (review m1): PP fails on all 43 H-accepted (hence
joinable [kernel]) controls whose completion closes (and on the reviewer's 193 more), but every H-accepted automaton
accepts a pure term at the root, so (root, root) ∈ R via S / S leaves alone and the y / τ leaves, where a soundness bug
would live, are never exercised. PP's soundness rests on the proof (reviewed once; the reviewer agrees) and on the
agreement of three independent implementations, not on the controls. Two structural consequences. (i) A join of twin fillings must **cross-generate**: each
side must literally build the other side's twin as an unapplied subterm exactly where the other keeps a raw copy (Lemma J);
the conveyor's re-entry cannot do that on the 40. (ii) **C72 and AC (C51) are incompatible on blocked instances**: a
blocked instance has no address witness (Proposition T [paper sketch, R69]), so if PP is sound, b1 / P1 is a
non-joinable K-free pair without an address witness and **C51 is false modulo Proposition T** (three unwritten gaps, plus
the (N) point the reviewer raises, gap (d) of §4.6). Route T is not hurt by this (AC was the twin-free alternative); if
Proposition T holds, the decision procedure's witness family must contain non-address (e.g. regular automaton)
certificates. I register **C73** (PP-completeness: every H-rejected one-hole context has a PP certificate for every
non-nested twin pair). Nested twin pairs (one side a subterm of the other) are outside Lemma J and C73 (review m2): the
open item **NN** (twin sides never nested, or the nested case handled separately). C73 with NN would replace C71(a),
C71(b′) and C72 at once and make C57 / C59 and C60 unnecessary on the one-hole side; with them the minimal open set
shrinks to **C44′, C73, NN (+ the multi-hole forms C73^H and NN^H for MH), Q10 unless folded**, plus C65 and the H side
only as long as MH is stated over reading certificates. C44′ is still the statement on which the
route stands or falls, and it still has no proof idea.

---

## 1. Task 1: the implication chain and route T, restated

### 1.1 Top link

**L0** [paper, trivial; R53 §1.1]. RTA #97 (decidability of = on S-terms) holds if every non-convertible pair has a
witness from an r.e. family whose members are sound (imply non-joinability): run join search and witness search in
parallel. Convertibility is joinability (`conv_iff_joinable` [kernel], Church–Rosser), reachability is decidable
(`stepsDecidable` [kernel]). The algorithm never recognises twins; twin-ness appears only in the completeness proof.
This is the residual cell of the pure-S verdict (`docs/pure-s-verdict.md`: Reach, Norm, Conv universality refuted;
the bare equational question is RTA #97).

**AC = C51** (twin-free top link). Every non-joinable pair of K-free terms has an address witness (distinct normal
subterms / different BEKW state / S-hnfs of different arity at one SpineBottom address of reducts).
`AddressAC.decidable_of_AC` [kernel]: ACd ⇒ an actual (Classical-free) decision procedure; `address_lift` [kernel].
**New**: AC is in tension with C72 (§4.6): under PP's soundness and Proposition T (a sketch with four gaps), AC is
false at b1 / P1.

**Witness families now in the kernel or near it**: address witnesses (`AddrWitness.not_joinable`); reading certificates
(`certOK_sound`, `certOKH_sound`, `gkCertOKH_sound`); Lemma E + certificate (`sep_of_elim_defer`); tree-automaton
negative certificates (`TwinInv.noRoute_of_invOK`, `TwinObstr.no_elimSep_of_obstrOK`); and, new on paper, PP (§4.3;
[paper, R69, reviewed once — reviewer could not break it]).
All are r.e. and per-instance decidable, so any union of them is admissible in L0.

### 1.2 Route T, per twin pair

```
RTA #97 decidable
  ⇐ L0                                                                       [paper, trivial]
  ⇐ every non-convertible (t, u) has a witness; strata:
(S1) signature-different: finite conflict path                               [kernel schema; general: paper R33]
(S2) Q10-partial: empty if Q10                                               [conjecture Q10; or fold into C44′]
(S3) deep-equal:
     ⇐ C44′: (t, u) ⟷* (C[τ⃗¹], C[τ⃗²]), C multi-hole, each (τ¹ᵢ, τ²ᵢ) an irreducible
             arity-1 free-atom twin pair (heterogeneous; arity collapse AR folded in)     [conjecture]
     ⇐ witnesses transfer through reducts                                     [kernel: address_lift,
                                                                                not_joinable_of_steps, CR]
     ⇐ per pair, for C[τ⃗¹] / C[τ⃗²]:
        (T0) C42 ≡ C43 (twin rule irrelevant)                               [kernel: FreeTwin.c42_eq_c43_of_
                                                                                R56irreducible, ycertified_iff_certified]
        (T1) Certified C ↔ Hacc C                                             [kernel: C45.certified_iff_Hacc]
        (T2) Hacc ⇒ joinable                                                  [kernel: C45.joinable_of_Hacc,
                                                                                FreeTwin.twinPair]
        (T3) H-rejected ⇒ not joinable:
          L(H) ∪ P ∪ P*A, any pair, no rh hypothesis for R56 pairs            [kernel: joinable_iff_Hacc_on_nfTwin1,
                                                                                not_joinable_of_inPStarA_FH]
          one hole, reading route (flat / Gross–Knuth certificate)            [kernel per instance: certOK_sound,
                                                                                c61_gk_iff; all N ≤ 9: c61_le9]
             … every H-rejected one-Y term N ≤ 13 has one                     [checked in Python, reviewer, R65]
             … universally (C61)                                              REFUTED [kernel: c61_false]
          one hole, certified class Ω (no route at any GK round):
             C71(a) dichotomy (route or (M)(C)(N) certificate)                [conjecture; exact ≤ 15, 7 open at 16]
             Ω_E: deferred elimination + heterogeneous final hit              [kernel: sep_of_elim_defer;
                                                                                48 instances kernel, 112 Python]
             Ω_B: blocked (no instance of that scheme exists)                 [kernel: no_elimSep_of_obstrOK,
                                                                                blocked_* (5); 35 Python]
               C72 on Ω_B                                                     [conjecture] → on the 40 known:
                                                                                PP holds [checked in Python, three
                                                                                implementations]; C72 there
                                                                                modulo PP NEW
             C71(b′): Ω = Ω_E ∪ Ω_B                                           [conjecture]
          ── alternative for the whole one-hole residual, NEW:
             C73: every H-rejected one-hole C has a PP certificate per        [conjecture; 40 + 60 + 28]
                  non-nested pair
             NN: nested twin pairs (outside Lemma J / C73)                    [open; none among P1–P4]
             PP ⇒ not joinable (normal, distinct, non-nested sides)           [paper, R69, reviewed once —
                                                                                reviewer could not break it]
          σ-side conditions (only for reading-based certificates):
             σ ∈ Σ_good: C57 on bad states ⇔ C58 ∧ C59                       [paper, R59, reviewed once]
               C58                                                            [kernel: TwinTowers.Free.C58]
               C59 (every S c S twin R56-reducible)                           [conjecture]
             rh-SUF for R56 pairs (C60)                                       [kernel: rhSuf_of_nfTwin1]
          multi-hole (MH = C53):
             heterogeneous reading, σ-persistence, P^H                        [kernel: TwinRouteH]
             Lemma E / 2E / glue                                              [kernel: lemmaE, lemma2E_0,
                                                                                mh_headhole_sep, theta_family_sep]
             populations (R63 24,288; widened 74,520)                          [kernel per certificate, modulo
                                                                                Python placement / map lists]
             uniform statement; Θ(X, S) at the hard placement; C65; H side    OPEN (Θ hard placement: Python basis)
```

### 1.3 What changed since R58, and why

| link (R58 §1.2) | R58 status | now | where |
|---|---|---|---|
| L0 + AC ⇒ decidable | paper | **kernel** (`decidable_of_AC`, `address_lift`); AC itself conjecture, now **in tension with C72** | §104, §4.6 here |
| (T0) C42 ≡ C43 per pair | paper (R58 §4.3) | **kernel** (`twinCheck_of_twin`, `FreeTwin.c42_eq_c43_of_R56irreducible`; no standardisation needed) | §104 |
| (T2) FreeTwin → TwinPair bridge | missing | **kernel** (`FreeTwin.twinPair`) | §104 |
| st-EQ | paper | **kernel** (`C43P.TwinPair.st_eq`) | §104 |
| rh-EQ | open | **replaced** by rh-SUF (`TwinFinalHit.RhSuf`), **kernel for R56 pairs** (`TwinOmega.rhSuf_of_nfTwin1`, Lemma Ω) | §106, §108 |
| σ-confinement C57 | open, two residuals | ⇔ C58 ∧ C59 on the bad states [paper, R59]; **C58 kernel**; C59 open (simplified, class B, descent C63) | §105, §107–§111 |
| C49 (R₀) on Σ_irr | open | replaced by C49-FH = **C61**; certificate form; Lemma C, σ-persistence, Gross–Knuth form all **kernel**; C61 **REFUTED [kernel]** at t₁, t₂, t₃ | §107–§121 |
| C47 residual | ⇐ C49 + EQ | ⇐ C71(a) ∧ C71(b′) ∧ C72 (R68) — or ⇐ C73 ∧ NN (new, §4) | §120–§123, §4 |
| MH (C53) | open, Lemma P gap | Lemma P's multi-hole step **kernel** (`not_joinable_multi`), σ-persistence **kernel**, head-hole case kernel per certificate on two populations; uniform statement / Θ hard placement / C65 / H side open | §112–§116 |
| C44′ | open, vacuous | **unchanged**; the conveyor members are twin-seeded, not evidence for it | — |
| Q10 | open, avoidable | unchanged | — |

Why the chain moved: the twin *layer* (how a pair enters a proof) became generic and kernel-checked (Stages 511–515);
the *visibility* core (does the reading reach the hole) was pushed to its natural universal form (C61, certificate /
Gross–Knuth form), checked through N = 13, and then refuted at N = 14 by the P₁ conveyor (Stages 526–528). Since then
(Stages 529–530) the work replaced visibility by separations of the specific failing contexts (Lemma E deferred) and an
obstruction proving that this replacement cannot reach 10 members.

---

## 2. Task 2: conjecture ledger C42–C73

| id | statement (short) | status | label / where |
|---|---|---|---|
| C42 | C[τ₁] ~ C[τ₂] ⇔ C is R_Y-certified | **≡ C43 per pair** outside `S S _` / `S S _` | [kernel] `FreeTwin.c42_eq_c43*` (§104) |
| C43 | C[τ₁] ~ C[τ₂] ⇔ C H-accepted | ⇐ [kernel]; ⇒ [kernel] on L(H) ∪ P ∪ P\*A; ⇒ open elsewhere (= C47 + MH) | §104, §106, §108 |
| C44 / C44′ | deep-equal non-convertible ⇒ (free-atom, irreducible arity-1, heterogeneous) twin substitution | OPEN, weakest; evidence vacuous ≤ 18 leaves | [conjecture] |
| C45 | H ⇔ certified | PROVED | [kernel] `C45.certified_iff_Hacc` |
| C46 | H-rejected contexts expose (any holes) | = C47 + MH; "expose" now too narrow (C61 false); read as "separate" | — |
| C47 | one-hole H-rejected ⇒ not joinable, per pair | OPEN; ⇐ C71(a) ∧ C71(b′) ∧ C72, or ⇐ C73 ∧ NN (C73 alone: non-nested pairs) | §122, §4 |
| C48 | AV(K), σ = 34 block | aux; no longer on the route (C49 route abandoned) | — |
| C49 | R₀ visibility | false at 13 A2 states [checked in Python]; superseded by C61 (refuted) | §103, §107 |
| C50 | no mute no-hnf S-term | aux (C48 only) | — |
| C51 (AC) | every non-joinable K-free pair has an address witness | OPEN; **false modulo PP and Proposition T** (three unwritten gaps, plus the (N) point the reviewer raises, gap (d); §4.6) | [paper sketch, R69] |
| C52 (EQ) | twins share st, rh | st [kernel] (`TwinPair.st_eq`); rh replaced by rh-SUF (C60) | §104, §108 |
| C53 (MH) | multi-hole / heterogeneous H-rejected contexts separate | OPEN in its uniform form; populations kernel per certificate | §112–§116 |
| C54 | no address-free descent | superseded (proof shape abandoned) | §101 |
| C55 | twins ⊂ Θ ∪ ⋃Ω_k | REFUTED | [kernel] `TwinKappa.not_C55` |
| C56 | bounded item distance (C48 / C49) | moot (C49 / C61 abandoned) | — |
| C57 | σ-confinement | on the 13 bad states ⇔ C58 ∧ C59 | [paper, R59, reviewed once] |
| C58 | no mixed-height tower twin | PROVED (NfTwin1 form) | [kernel] `TwinTowers.Free.C58` |
| C59 | every `S c S` twin R56-reducible | OPEN (⇔ class-B twins reducible; ⇐ C63) | §109, §111 |
| C60 | rh-SUF | PROVED for NfTwin1 pairs | [kernel] `rhSuf_of_nfTwin1` |
| C61 | C49-FH: every H-rejected one-Y term at Σ_good has a certificate | REFUTED | [kernel] `TwinInvCerts.c61_false` |
| C62, C62′ | conditional twins at activation patterns tame | search targets, not in the open set | §109, §111 |
| C63 | no heterogeneous cancellation in `S c S` descents (⇒ C59) | OPEN; ⇐ C64 ∧ no S1 ∧ no self-nested S2 | §111, §113 |
| C64 | S2 ⇒ twin | OPEN | §113 |
| C65 | no arity-≥2-strict twin at a good state | OPEN; `S a` half [kernel] `TwinElim.d0_not_good` | §113, §114 |
| C66 | router rigidity | OPEN | §115 |
| C67 | Stab reducts B-core-free | REFUTED [checked in Python; kernel part `C67.bcore`] | §117, §118 |
| C67′ | some Stab reduct B-core-free | conjecture; vacuous at t₁; moot | §117 |
| C68 | non-Stab terms expose via a node | REFUTED modulo Lemma N1 | §120 |
| C69 | every Stab reduct has R | conjecture; moot (C61 gone) | §119 |
| C70 | t₁ has no route on any GK iterate | PROVED | [kernel] `TwinInvCerts.c70` |
| C71(a) | dichotomy: route on a GK iterate or (M)(C)(N) certificate | OPEN; exact through N = 15, 7 undecided at 16 | §122 |
| C71(b) | Lemma E + final hit separates every certified member | REFUTED as stated (10 blocked) | §122 |
| C71(b′) | every certified (C, pair) is in Ω_E ∪ Ω_B | OPEN | §122 |
| C72 | blocked (C, pair) ⇒ not joinable | OPEN as a universal; **holds on all 40 known instances modulo PP** | PP on the 40 [checked in Python, three implementations]; PP soundness [paper, R69, reviewed once — reviewer could not break it] §4 |
| **C73 (new)** | **PP-completeness**: for every twin pair (normal, distinct, neither a subterm of the other) and every H-rejected one-hole C, some automaton with (M), (C), (Y) for both sides and (PP) exists | conjecture; nested pairs not covered (NN) | §4.7 |
| **C73^H (new)** | multi-mark PP-completeness for MH, under the cross-hole non-nesting hypothesis NN^H | conjecture; not run; Lemma L / J for it not written out | [paper sketch, R69] §4.7 |
| **NN, NN^H (new)** | NN: irreducible arity-1 free-atom twin sides are never nested (or the nested case is handled separately, e.g. C47 kept for nested pairs); NN^H: in a heterogeneous multi-hole filling no side of hole i is a subterm of a side of hole j, across holes and on the same side (or that case handled separately) | OPEN; NN holds for P1–P4 [checked in Python, reviewer]; no general lemma known | §4.7 (review m2) |
| AR | arity collapse | inside C44′ | — |
| Q10 | non-34 K-free terms have an hnf | OPEN, avoidable | — |

Redundancy and implications (all [paper, R69] unless labelled):
* C73 ∧ NN ⇒ C47 (via PP soundness) ⇒ C72 and makes C71(a), C71(b′) unnecessary; C73 alone gives C47 for non-nested
  pairs only (review m2); C71(b′) ∧ C72 ∧ C71(a) ⇒ C47 as R68 states.
* C73 has no σ or rh hypothesis, so **on the one-hole side C57 / C59 and C60 are needed only for reading-based
  certificates**. If C73 and NN hold for every irreducible twin pair, C59 drops out of route T's one-hole residual (a twin
  at σ = 31, if it exists, is handled by its PP certificate). C59 remains needed by MH as long as MH uses Lemma 2E's
  certified-map sets (which are σ-dependent) — unless MH is also moved to PP (C73^H, §4.7).
* C63 ⇒ C59; C64 ∧ no S1 ∧ no self-nested S2 ⇒ C63 [paper, R63, reviewed once]; C66 blocks C64's only known failure
  mechanism.
* AC (C51) and C72 cannot both hold on the 40 blocked instances, modulo PP and Proposition T (four gaps; §4.6).

---

## 3. The recomputed minimal open set

Verified against §§122–123, not copied. **Current (R68) set**: C44′; C59 (via C63 ⇐ C64 ∧ no S1 ∧ no self-nested S2;
C66); C71(a); C71(b′); C72; MH (C53) = uniform head-hole statement, the Θ(X, S) family at the hard placement, C65 and the H
side; Q10 unless folded. This is correct as R68 / §122 state it; Task 3 below makes three of its items (C71(a), C71(b′),
C72) replaceable by C73 together with NN (nested twin pairs, review m2).

Probabilities are honest guesses, not computed: (i) that the statement is true, (ii) that it is closed (proved or
refuted, reviewed) within about five stages.

### 3.1 C44′ — weakest link, unchanged

* **Statement.** A non-convertible pair with no finite conflict path is convertible to (C[τ⃗¹], C[τ⃗²]) with C multi-hole
  and each (τ¹ᵢ, τ²ᵢ) an irreducible arity-1 free-atom twin pair (heterogeneous; AR folded in).
* **Prove:** construct the twin pair from the common infinite structure of a deep-equal pair; no idea exists.
  **Refute:** a deep-equal non-convertible pair whose difference is not a twin substitution, e.g. two different
  self-reproducing engines with the same infinite reading tree (the S analogue of Y vs Θ in λ). §4.6 makes this sharper:
  if AC is false, non-convertible pairs without an `AddressAC` address witness exist (the blocked twin fillings, modulo
  PP and Proposition T), so the
  "deep-equal" region is genuinely inhabited; C44′ says all of it is twin-generated.
* **Evidence:** vacuous through 18 leaves (R54); every deep-equal non-convertible pair ever seen is twin-seeded.
* **P(true) ≈ 0.45; P(closed in 5 stages) ≈ 0.02.**

### 3.2 The one-hole residual: C71(a), C71(b′), C72 — or C73

* **C71(a)** (route or (M)(C)(N) certificate per term). Prove: a regular-invariant completeness theorem; refute: a term
  with neither (the 7 slow-plug N = 16 terms are candidates; GK to 65 rounds and K ≤ 5–6 inconclusive). Evidence: exact on
  14,628,937 H-rejected one-Y terms N ≤ 15. **P ≈ 0.6 / 0.05.**
* **C71(b′)** (every certified (C, pair) eliminable or blocked). Prove: hard (two certificate kinds must cover Ω).
  Refute: a certified member in neither (774 R67 + 109 N = 16 certified terms unsorted). **P ≈ 0.5 / 0.15** (refutation
  by an unsorted member is the likely closure).
* **C72** (blocked ⇒ not joinable). On the 40 known instances: holds if PP is sound (§4). Universal: needs PP (or another
  regular separation) on every blocked instance. **P ≈ 0.9 / 0.4** (the 40 instances can be pinned in a stage; the
  universal is C73's restriction).
* **C73 (new)**, the alternative. Prove: a completion argument showing that the y-rule completion of an H-rejected C[y]
  never forces the root pair (a regular invariant "a raw copy is never matched by a manufactured twin side");
  refute: an H-rejected one-hole C whose y-closed completions never satisfy PP at any K, or a joinable H-rejected twin
  instance (which would refute C43 itself). Evidence: 40 / 40 blocked, 60 / 60 random H-rejected N = 5–10, 28 / 28 on the 7
  undecided N = 16 terms × P1–P4 (§4.5, where C71(a) is stuck), t₁ / P3 and the separated member `S (S S) (S y) P₁ S` / P3;
  all at K ≤ 3, all but the 18 + 8 blocked K = 2 / 3 automata at K = 1. **Caveat** (review m1, n5): on every
  PP-passing automaton L(root) contains no pure term, and on every H-accepted one it does; "no pure term in L(root)" is
  necessary for PP but not sufficient, and this report did not measure on how many of the 60 random H-rejected
  automata the y / τ leaves ever reach root-relevant states, so the random 60 / 60 does not distinguish "PP holds" from
  "no pure term in L(root)" and is partly trivial evidence. C73 is stated for non-nested pairs; nested pairs are NN.
  **P(true) ≈ 0.55 / P(closed) ≈ 0.05** as a universal; per-instance it is cheap.

### 3.3 C59 (only while reading certificates are used)

* **Statement.** Every twin (`S c₁ S`, `S c₂ S`) is R56-reducible (⇔ every class-B twin is; ⇐ C63).
* **Prove:** the `S c S` descent (Theorem D) with C64 and the S1 / self-nested S2 exclusions; **refute:** an irreducible
  class-B twin, κ-type at an uncovered differing region. Evidence: 2,140 + 3,632 + 149 pairs to c ≤ 24 leaves, all
  reducible (82 + 149 class B). **P ≈ 0.7 / 0.15.** Redundant on the one-hole side under C73 (§2).

### 3.4 MH (C53): the uniform head-hole statement, the Θ(X, S) hard placement, C65, the H side

* **Statement.** Multi-hole H-rejected contexts outside P_Z separate, for heterogeneous fillings.
* **Prove:** glue (kernel) + per-state uniform certification; or a multi-mark PP (C73^H, §4.7) which needs no state
  map at all. **Refute:** a heterogeneous joinable instance at an uncertified map. Evidence: 24,288 + 74,520 instances
  kernel per certificate (modulo Python lists); the Θ hard placement certified on a Python basis (R66); C65 55 / 55 `S a b`
  pairs ≤ 18 leaves at state 13; the H side (H acceptance of heterogeneous fillings) never examined. **P ≈ 0.75 / 0.1**
  for the uniform statement; Θ hard placement **0.9 / 0.3**; C65 **0.8 / 0.2**.

### 3.5 Q10 — avoidable, unchanged (**P ≈ 0.9 / 0.03**).

### 3.6 A smaller sufficient set

**Route T, current form** (R68): {C44′, C59, C71(a), C71(b′), C72, MH (uniform, Θ hard placement, C65, H side), Q10}.
**Route T with PP** [paper, R69]: **{C44′, C73, NN, C73^H, NN^H, Q10}** — C73 covers the one-hole residual for every
non-nested pair, with no σ, rh or route hypothesis, and NN (review m2) covers or excludes nested pairs; C73^H (the
multi-mark form, one mark kind per hole, leaf pairs (yᵢ, yⱼ) allowed when τ¹ᵢ = τ²ⱼ) would cover MH for hole families
satisfying NN^H (no side of hole i a subterm of a side of hole j, across holes and on the same side), including the hard
placement, C65's role (arity hypotheses of Lemma E are not used) and the H side (PP does not use H); NN^H covers or
excludes the rest. The price: everything is pushed into two regular-completeness conjectures and two non-nesting items;
C73^H has not been run at all, and its Lemma L / J are not written out. With C73 but MH kept in reading form the set is
{C44′, C73, NN, C59, MH (as now), Q10}.
**AC route**: {C51} alone. C51 is false modulo PP and Proposition T (three unwritten gaps, plus the (N) point the
reviewer raises, gap (d); §4.6).

---

## 4. Task 3: are the blocked fillings joinable?

### 4.1 Setting

The 10 blocked members carry the hole as `S (S y)` (or deeper) in a W′-copy fed to the conveyor. For b1 =
`S S S (S (S y)) P₁` and Z = `S (S (S y)) P₁`: b1 ⟶ `S X (S X) P₁` (X = `S (S y)`) ⟶* `y (P₁ Z) (y F (E F))` with
E = `P₁ (P₁ Z)`, F = `P₁ Z E` [hand computation]; both head y's are applied (eliminable), while every other y sits in a
Z-copy handed to the conveyor. P₁ has exactly one redex at every step (conveyor lemma, R66) and keeps re-emitting copies:
some reach head position (eliminable), others only ever sit behind closed doors (R67 §1.4, R68 §1.3). At every labelling
round, the copies of each label split into both kinds (R68 §1.5, `yapp.py`), so neither finite elimination (Lemma E needs
**all** copies of a label applied) nor frozen difference (needs **no** copy applied) applies label-wise.

### 4.2 Lemma L (marked lifting) [paper, R69, reviewed once — reviewer could not break it]

Let 𝒜 be an automaton over {S, y, app} (leaf S ↦ 0, y ↦ 1) with (M) C[y] ∈ L(root), (C) closure under S-steps
(`TwinInv.Closed`, so `TwinInv.runs_steps` [kernel]), and (Y) the y-rule for τ_s (`TwinObstr.YRule` [kernel def]). Let
τ_s be normal. *Every reduct u of C[τ_s] has a lift v ∈ L(root) with v[y := τ_s] = u.*

*Proof.* Induction on the reduction; the lift of C[τ_s] is C[y]. Let u = v[y := τ_s] → u′ by contracting S a b c at r.
Look at the four pattern nodes r, r0, r00, r000 (the redex, `S a b`, `S a`, `S`). If none is a y-position of v, v has the
same redex, v → v′ with v′[y := τ_s] = u′ (substitution commutes with S-steps, `Steps.subst2`'s mechanism), and
v′ ∈ L(root) by (C). A y-position at r is impossible (τ_s normal); strictly above r impossible (the redex would lie
inside a normal τ_s). A y at r00 or r000 is an applied y (the function part of r0 or r00), and (Y) covers any applied y,
so it is replaced by τ_s exactly as in the r0 case below (review n1: no restriction to τ_s = `S p q` is needed; for twin
sides of that form these cases do not even arise). At r0 the redex is τ_s c and
v has `y c′` there; by (Y) the run of `y c′` into q is matched by a run of `τ_s c′` into q, so v with that one y replaced
by τ_s is still in L(root) (`runs_subst2`'s mechanism, one occurrence) and is a lift of u; now the first case applies. ∎

So **raw copies** (marks, never yet applied) are exactly the y's of a lift; a copy is unmarked at the moment it is used as
a function. (R68's frozen-difference scheme required that this never happens; the y-rule makes it harmless.)

### 4.3 Lemma J (join anatomy) and Proposition PP [paper, R69, reviewed once — reviewer could not break it]

**Lemma J.** Suppose τ¹ ≠ τ² are normal, neither a subterm of the other, 𝒜 satisfies (M), (C) and (Y) for both sides,
and C[τ¹] ⟶* w ⟵* C[τ²]. Let v₁, v₂ be lifts of w (Lemma L, side 1 and side 2) and M₁, M₂ their y-positions. Then
M₁ ∩ M₂ = ∅, no position of one is below a position of the other, **v₂ carries a literal τ¹ at every position of M₁ and
v₁ a literal τ² at every position of M₂** (cross-generation), and v₁ = v₂ elsewhere.

*Proof.* w|m = τ¹ for m ∈ M₁ and = τ² for m ∈ M₂; a common or nested position would make τ¹ = τ² or one a subterm of the
other. Outside M₁ ∪ M₂ both lifts equal w. ∎

**Proposition PP.** Let R ⊆ Q × Q be the least set containing (0, 0), (1, p) for p ∈ runs(τ¹), (p, 1) for p ∈ runs(τ²),
and closed under componentwise application ((a, a′), (b, b′) ∈ R, (a, b, q), (a′, b′, q′) ∈ δ ⇒ (q, q′) ∈ R). If
(root, root) ∉ R, then **C[τ¹] and C[τ²] are not joinable**.

*Proof.* By Lemma J, a common reduct w gives v₁, v₂ ∈ L(root) aligned on the tree of w with the leaves (y, τ¹), (τ², y)
and identical S-leaves; induction on that tree with the two runs into root puts (root, root) in R. ∎

Remarks. (N) is not used, nor H-rejection, σ, rh-SUF or the twin law; the pair (y, y) is excluded by τ¹ ≠ τ². Allowing
(y, y) as a leaf must put (root, root) back (the diagonal of C[y] itself): a built-in control, satisfied on every automaton
tested. **PP-pass ⇒ L(root) contains no pure term** (review m1): a pure term in L(root) puts (root, root) in R on the
diagonal alone, from the (0, 0) leaf. So any automaton accepting a pure term at the root fails PP whatever the twin
sides, and a failure there says nothing about the y / τ leaves. A kernel form needs: a pair-run inductive over
`TwinInv.Runs`, a Boolean `pairOK` with soundness, Lemma L (one-occurrence version of `runs_subst2` plus `runs_steps`),
Lemma J over `C45.GT` with `toY`, and the hypotheses τ¹, τ² normal, τ¹ ≠ τ², neither a subterm of the other, as
Boolean checks (review n4). Small to medium; no new semantics.

**Review** [paper, R69, reviewed once — reviewer could not break it]: Lemma L checked against the kernel definitions
(`TwinInv.Runs`, ∃-run semantics, `Closed`, `runs_step`, `TwinObstr.YRule`); the case split is complete; the invariant
holds along an arbitrary reduction (induction on steps, not GK), each side's lift built separately, so copies applied on
one side and not the other, at different times, are handled. Duplication, erasure and τ as an argument are the
"no y-position in the pattern" case. Joins of applied copies through the twin law never have to be modelled (applied
copies are literal τ_s in the lift; the diagonal covers them). Lemma J is a position argument on one fixed common
reduct, needing neither confluence nor residuals. The pair product over-approximates both runs under ∃-run
nondeterminism. The only hypotheses used are τ¹, τ² normal, distinct and non-nested, and (M), (C), (Y) for both sides;
the twin property is not used, so PP is a general separation certificate for any such pair.

### 4.4 Results on the blocked class [checked in Python, exact]

`pp.py` (own parser, own subset runs, own (M), (C), (Y) re-check, indexed worklist for R) and `pp2.py` (naive round-based
fixpoint for R, no shared code) agree on R exactly on 93 automata (all of this report's except the 28 large `und16` ones).
`pp2.py` re-checks only R, not (M), (C), (Y), and was not run on the 28 `und16` automata (review n2). The reviewer's
`mypp.py` (written from this report's definitions only; sides built constructor by constructor from `TwinFamilies.lean`,
matching `pp.PAIRS`; own parser, runs, (M), (C) (indexed `closedOK`), (Y), and R saturated by left-state index) was run on
**all 174 saved automata** and the 5 fixture certificates: blkK1/2/3 40 / 40 PP, und16 28 / 28, rej 60 / 60, acc 0 / 43,
ctl 1 / 3; every automaton passes (M), (C), (Y), and (root, root) ∈ R once (y, y) is allowed; all P1–P4 sides are
normal and no pair is nested; the fixture's `noy` automaton fails (Y) 5 + 5 and `pos` t₁ / P3 passes PP — all verdicts
agree with this report [checked in Python, reviewer; `review_r69/all_mypp.jsonl`].

| set | automata | (M) (C) (Y) | PP | file |
|---|---|---|---|---|
| Stage 530 fixture: `blocked_*` b1 / P1, P3, P4; b5 / P3; b6 / P2 (the kernel-blocked five) | 5 | all pass | **5 / 5** | `pp_fixture.out` |
| all 10 blocked members × P1–P4, regenerated with R68's machinery at R68's K (14 at K = 1, 18 at K = 2, 8 at K = 3), **now saved** | 40 | all pass; (N) also (no route value at the root) | **40 / 40** | `blk.jsonl`, `aut/blkK*.json` |
| mutation control (Stage 530 `noy`, R68's `noy_m1_P1/P3`: no y-closure) | 3 | (Y) fails on every match | not a certificate | `pp_fixture.out`, `pp_review_r68.out` |
| separated members, positive controls (t₁ / P3 at K = 1, 2; `S (S S) (S y) P₁ S` / P3) | 3 | pass | 3 / 3 (consistent: separated [kernel] / [checked in Python]) | `pp_review_r68.out` |
| **H-accepted random one-Y contexts** (N = 5–10, pairs cycled), joinable by `C45.joinable_of_Hacc` [kernel] | 60 (43 close at K = 1) | pass where closed | **0 / 43** (17 completions did not close within caps); forced: a pure term in L(root) on all 43, so not a test of PP soundness (review m1) | `ctl_acc.jsonl` |
| reviewer's new H-accepted controls (240 random one-Y contexts, seed 69069, N = 5–12, disjoint from `ctl_acc`, P1–P4 cycled; K = 1, 20 s cap) | 240 (193 close) | pass on all 193 | **0 / 193**; a pure term in L(root) on all 193 (same caveat) | `review_r69/acc2_out.jsonl` |
| hand controls `y S`, `S S y S` (H-accepted); `y (S y)` (H-rejected) | 3 | pass | 0 / 2; 1 / 1 | `aut/ctl_*.json` |
| **H-rejected random one-Y contexts** (N = 5–10) | 60 (60 close at K = 1) | pass | **60 / 60** (no pure term in L(root) on any; whether the y / τ leaves reach root-relevant states not measured, review n5) | `ctl_rej.jsonl` |
| … of which both fillings normalise (≤ 300 GK rounds, 200,000 nodes) | 33 | — | normal forms differ in **33 / 33** (consistent) | `nfcheck.out` |
| the 7 undecided N = 16 terms × P1–P4 (C71(a) open there) | 28 | (M) (C) (Y) pass; (N) **fails** on all 28 | **28 / 28** (§4.5) | `und16.jsonl`, `und16_retry.jsonl` |

R68's transition counts are reproduced (383 / 405 / 393 / 414 …; three differ by one, 460 / 461, 493 / 494, 327 / 326,
a counting difference of the completion object; the saved files are the reference now). The 35 blocked automata that
Stage 530 did not pin are no longer "not saved" (R68 review n3).

**What the controls test** (review m1). The reviewer's `diag.py` computes whether some pure S-term is in L(root): it is
on **every** H-accepted automaton (43 / 43 and 193 / 193) and on **no** PP-passing one (40 + 60 + 28). A pure term in
L(root) puts (root, root) in R from the (0, 0) leaf alone, so "0 / 43 H-accepted pass" is forced and never exercises the
y / τ leaves, where a soundness bug would live; the H-accepted controls show only that completion does not wrongly
exclude pure terms. PP's soundness rests on the proof (§4.2–§4.3, reviewed once; the reviewer agrees) and on the
agreement of three independent implementations, not on the controls. The reviewer also searched for a cross-generating
join to test PP against (arbitrary pairs of normal, distinct, non-nested pure-S terms ≤ 6 leaves; bounded BFS, 3,000
reducts, size ≤ 60): 1,000 pairs × 175 contexts with an unapplied y and 50 pairs × 350 contexts with applied y allowed,
**0 joinable instances** [measured, reviewer; `review_r69/joinsearch.py`] — consistent with Lemma J, not evidence about
PP.

**Reading.** On every blocked instance the product never reaches (root, root): the automaton separates "a raw y here"
from "a literal twin side here" in every context that can reach the root. That is the regular form of the conveyor
mechanism: re-emitted W′-copies are either consumed (y-rule) or stay raw; nothing in L(root) ever manufactures an
unapplied literal twin side where the other side keeps a raw copy.

### 4.5 The 7 undecided N = 16 terms

The seven `S S S (S (S y)) (S (S (S X)))` terms on which both of C71(a)'s semi-decisions fail (no route on GK rounds
0–65, and every completion K ≤ 5–6 admits a route value at the root; R68 §2.1) were run through `gen.py` at K = 1 for each
of P1–P4 [checked in Python, exact]: **28 / 28 PP certificates** (6,866–30,428 transitions; 26 within 60 s, two P4
completions needed a 500 s cap, `und16_retry.jsonl`). On every one of them (N) **fails** (a route value at the root, as R68
found), yet (root, root) ∉ R. So for the twin fillings of these contexts by P1–P4, non-joinability holds (modulo PP
soundness) although C71(a) cannot even classify the contexts. This is the clearest sign that the pair-specific regular
certificate, not the pair-independent reading, is the right object for C47. (`pp2.py` was not run on these 28: its naive
fixpoint is quadratic in the transition count; the reviewer's `mypp.py` was, 28 / 28 PP.)

### 4.6 What a join would have to look like, and the tension with AC

**A join must cross-generate** (Lemma J). Any common reduct of twin fillings contains raw copies on both sides (for
H-rejected C: if v₁ had no y, w would be a y-free reduct; lifting through R_Y and `ycertified_iff_certified` would make
C certified, i.e. H-accepted by `certified_iff_Hacc` — [paper sketch, R69]; PP does not need this). So each side must
**literally build** the other side's twin as an *unapplied* subterm at exactly the positions where the other keeps a raw
copy. The twin law cannot help there (it equates τ¹ a and τ² a, never τ¹ and τ²), and the y-copy re-entry of the conveyor
only moves raw copies or consumes them. A commuting diagram "all copies eventually applied" is impossible at every finite
stage (some raw copy survives in every reduct, by H-rejection and non-erasure — [paper sketch, R69]: the same
certified ⇔ y-free-reduct argument as above, review n3); the only escape, cross-generation, is
what PP excludes, and it is excluded on all 40.

**Proposition T (blocked ⇒ no address witness)** [paper sketch, R69; gaps (a)–(d) below]. Let (C, pair) be blocked.
Then the K-free pair (C[τ¹], C[τ²]) has no `AddressAC.AddrWitness`.
*Sketch.* Given reducts t′, u′ and an address A, complete both to D[τ¹], D[τ²] for one R_Y-reduct D of C[y] (gap (b)),
persist the extracted subterms (`SpineBottom.extract_persist`), and read A on D[τ^s] as a σ-route on D (gap (a)). The
extracted pair is (d[τ¹], d[τ²]) for one d. Different BEKW state is impossible (`TwinPair.st_eq` [kernel] and
compositionality of st); different S-hnf arity needs d = y (a route to y, excluded by (N) through `R_of_route`); distinct
normal forms need a y inside a normal d, which the reading reaches by s1 / s2 / sc (gap (c)), again excluded by (N).
*Gaps:* (a) the converse of Lemma C (real reading on `fillG τ v` ⇒ σ-reading on v) for `S a b`-shaped fillers, sketched in
R60 §4 and never written (R61 withdrew the shape dependence only for the soundness direction); (b) the completion lemma
"every reduct of C[τ_s] reduces to D[τ_s] for an R_Y-reduct D" with confluence of R_Y (orthogonal: S plus a left-linear
template rule; standard but not written), and with a **common** D for two independently chosen reducts t′, u′, which also
needs v₁, v₂ joined in R_Y (review m3); (c) inside a normal y-containing subterm every y is reachable by the reading;
(d) (the (N) point, review m3) the address in `AddrWitness` is a SpineBottom `extract` on real reducts and can enter a
raw τ¹ / τ² copy and read *inside* it (τ¹ = `S A B` vs τ² = `S A′ B′` with A ≠ A′ normal gives a separation there);
Proposition T must show that every such address passes through a y-position of D, so that (N) excludes it. The d = y
case above covers this only if "route" covers prefixes that continue past y; not spelled out.

**Consequence.** If PP is sound and Proposition T holds, b1 / P1 (and the other 39) are **non-joinable K-free pairs
without an address witness**: C51 is false modulo Proposition T (three unwritten gaps, plus the (N) point the reviewer
raises, gap (d)). Exactly one of {C72 at b1 / P1, C51} can hold, modulo PP and Proposition T. This does not touch route
T or L0: PP certificates are r.e. and sound, so they can join the witness family. It would mean that the address
witnesses of `AddressAC.AC` alone do not suffice for L0, and that the witness family needs non-address certificates
such as regular invariants (automata), which is also what C70 and the obstructions already used. (Whether any other
finite-address notion could suffice is not claimed.)

**What a joinable blocked pair would refute** (if one existed elsewhere; on the 40 it is now excluded modulo PP):
C72 at that pair; C43's hard direction (= C47(pair)) at that context, hence C46 / C47 as universals and C73; route T's
strategy "H-rejected ⇒ separated" there (C44′ is untouched: it is about non-convertible pairs). It would support AC (no
address witness, and joinable). It would **not** decide RTA #97 and would not touch any kernel theorem.

### 4.7 C73, registered

**C73** (new, conjecture). *For every pair (τ¹, τ²) of normal, distinct pure S-terms, neither a subterm of the other,
that is an irreducible arity-1 free-atom twin pair, and every one-hole context C with `Hacc C = false`, there is a
nondeterministic tree automaton over {S, y, app} with (M), (C), (Y) for τ¹ and τ², and (PP).*
* C73 + PP soundness ⇒ C47 for every **non-nested** pair: no σ ∈ Σ_good, no rh-SUF, no route, no C71. Nested twin pairs
  (one side a subterm of the other) are outside Lemma J and C73 (review m2). Open item **NN**: prove that irreducible
  arity-1 free-atom twin sides are never nested (true for P1–P4 [checked in Python, reviewer]; no general lemma known),
  or handle the nested case separately (keep C47 for nested pairs). Only C73 ∧ NN gives C47 for every pair.
* Per instance it is a semi-decision (enumerate K or completion strategies), like C71(a).
* Multi-mark form **C73^H**: one mark kind yᵢ per hole, leaves (yᵢ, p) for p ∈ runs(τ¹ᵢ), (p, yᵢ) for p ∈ runs(τ²ᵢ), and
  (yᵢ, yⱼ) when τ¹ᵢ = τ²ⱼ; the y-rule per mark kind. With several holes Lemma J also needs **NN^H**: no side of hole i
  is a subterm of a side of hole j, across holes and on the same side (τ¹ᵢ ⊂ τ¹ⱼ is harmless only by luck of the
  alignment; τ¹ᵢ ⊂ τ²ⱼ breaks it; review m2). Lemma L and J generalise **under NN^H** [paper sketch, R69; not written
  out]; C73^H is stated for hole families satisfying NN^H, and NN^H (or a separate treatment of the nested multi-hole
  case) is an open item beside it. Not run.
* Evidence and caveats: §4.4 (all at small N, four pairs, mostly K = 1). The H-accepted controls (0 / 43, 0 / 193) do not
  test PP soundness (review m1); the random H-rejected 60 / 60 is partly trivial (no pure term in L(root), necessary
  for PP but not sufficient; the share where the y / τ leaves reach root-relevant states was not measured, review n5).
  The 17 H-accepted controls that did not close are irrelevant to soundness but show that completion with the y-rule is
  not always finite at K = 1 (P2 / P4 mostly).

---

## 5. Task 4: ranked recommendation

Ranked by (expected progress on the open set) × (certainty).

1. **Stage 532 (kernel, medium, high certainty): PP in the kernel.** `TwinPP.lean`: pair runs over `TwinInv.Runs`, a
   Boolean `pairOK δ τ¹ τ² root` with soundness, Lemma L (one-occurrence y-rule substitution + `runs_steps`), Lemma J over
   `C45.GT` and `toY`, and `not_joinable_of_pairOK : Closed δ → Runs δ (toY C₀) root → YRule δ (toY x₁) → YRule δ (toY x₂)
   → pairOK … = true → ¬ Joinable (fill (toCtx C₀) τ¹) (fill (toCtx C₀) τ²)`, with the hypotheses Lemma J needs stated
   explicitly (review n4): τ¹, τ² normal, τ¹ ≠ τ², and neither a subterm of the other — cheap Boolean checks (a `subterm`
   test, `NormalForm` by `decide`). Instances: the 5 `blocked_*` automata (already
   in `TwinInvariantObstrCerts.lean`) and the 35 saved here (`aut/blkK*.json`), negative controls (H-accepted automata
   fail `pairOK`; the `noy` automaton fails `YRule`). Outcome: **C72 on all 40 known blocked instances [kernel]** — the
   first kernel separation of contexts that no reading certificate reaches. §4.2–§4.3 have had one adversarial review
   (Stage 531, §7: sound as stated).
2. **Stage 533 (compute, laptop + lefford, medium certainty): C73 at scale.** Run PP on (a) all H-rejected one-Y terms
   N ≤ 12 × P1–P4 (and κ), K = 1, then K = 2 on the failures; (b) R67's 816 + R68's 109 certified terms (Ω, unsorted:
   C71(b′)'s domain); (c) H-accepted controls of the same size (must all fail; a check of completion only, not of PP
   soundness, review m1); record for (a) on how many automata the y / τ leaves reach root-relevant states (review n5).
   A clean (a) + (b) makes C73 (with NN) the one-hole
   residual and retires C71(a), C71(b′), C72, and (on the one-hole side) C59 / C60. A failure is informative either way:
   an H-rejected C with no PP certificate at K ≤ 3 is the next candidate for a joinable twin instance.
3. **Stage 534 (paper + kernel, medium–hard): Proposition T, i.e. ¬AC.** Write the converse of Lemma C (gap (a)) and
   the R_Y completion lemma with a common D (gap (b)) and close gaps (c) and (d); then `¬ AddressAC.AC` at b1 / P1 from
   Stage 532's PP instance.
   This would be the first kernel theorem that a natural twin-free decision strategy fails, and it re-targets the top link
   to "address or regular witnesses".
4. **Different open item — MH via C73^H (compute, then kernel).** Implement the multi-mark product on R62 / R63's 184
   two-hole placements (both labellings) with heterogeneous census pairs, **including the uncertified maps and the Θ(X, S)
   hard placement** (X as an inert third mark). If it closes these, MH's uniform statement, the hard placement and C65's
   role all reduce to C73^H (with NN^H checked per placement). Alternative with no PP dependency: C59 via the router census (C66) and a proof attempt of
   C64 at non-root two-hole nodes (R63's open configuration).
5. (Low) The 7 undecided N = 16 terms under C71(a) only matter if C73 is not adopted.

**Not recommended:** more deferred-elimination certificates (Ω_E is a symptom of reading certificates; PP subsumes the
separation goal), larger GK censuses for C71(a), more twin-family kernel files.

**Honest assessment.** Can this route decide RTA #97? Not by itself. Everything except C44′ is now either kernel, or a
per-instance-decidable regular statement with clean evidence (C73, C73^H; NN, NN^H open), or avoidable (Q10). PP is the most useful
new idea since C45: it separates exactly where reading fails, and it does so without σ, rh or route hypotheses. But the
two regular-completeness conjectures C73 / C73^H are universal statements over contexts, of the same kind as C71(a),
and none of them has a proof idea beyond "completion closes". And C44′ — that every deep-equal non-convertible pair is
twin-generated — remains a completeness conjecture of the same order as the problem; Proposition T, if its gaps close,
makes it more urgent, because it implies that the deep-equal region contains non-convertible pairs that no
`AddressAC` address separates, so any
proof of decidability must classify that region. Realistic outcome of the next five stages: C72 kernel on the 40, C73
evidence at scale (or a sharp counterexample), and ¬AC in the kernel if Proposition T's four gaps close. A decision of
RTA #97 is not in sight; a theorem "RTA #97 is decidable iff C44′ (given C73, NN, C73^H, NN^H)" is. RTA #97 open.

---

## 6. Files, compute log, kernel names

**Code and artefacts** (`probes/prototypes/stage531/`, untracked):
* `pp.py` — PP checker (own parser, runs, (M), (C), (Y), product R, witness reconstruction); `pp2.py` — naive second
  implementation of R; `gen.py` — y-rule-closed completion (Stage 529 machinery, read-only import of `stage527/compl.py`,
  `stage529/fdcert.py`, `stage529/blockall.py`) + PP, saves every automaton; `runlist.sh` — one process per item under
  `timeout`; `mkctl.py` — random controls (H by `stage508/rlib.hacc`, read-only); `nfcheck.py` — normal-form consistency.
* Inputs: `blk_K{1,2,3}.tsv`, `ctl_acc.tsv`, `ctl_rej.tsv`, `und16.tsv` / `und16.txt` (from `stage529/lefford_out/c16.jsonl.gz`).
* Outputs: `pp_fixture.out` (= the fixture run quoted in §4.4), `pp_review_r68.out`, `blk.jsonl`, `ctl_acc.jsonl`,
  `ctl_rej.jsonl`, `und16.jsonl`, `und16_retry.jsonl`, `nfcheck.out`, `pp2.out`; **all automata** in `aut/` (`blkK*`, `acc_*`, `rej_*`,
  `und16_*`, `ctl_*`; JSON as R68's `dumpblk.py`: leaves S ↦ 0, y ↦ 1, `root`, `trans`).

**Compute log** (laptop; each job under `memguard.sh 12000` and `timeout`, one at a time):

| run | time | notes |
|---|---|---|
| `pp.py fixture` | < 2 s | 5 + 2 automata |
| `gen.py` / `runlist.sh` blocked K = 1 / 2 / 3 | ≈ 1 min / 2 min / 4 min | 40 automata, all closed |
| controls H-accepted | first batch stopped by PID (one completion ignored its time cap); rerun per item with `timeout 70` | 43 closed, 17 capped |
| controls H-rejected | ≈ 2 min | 60 closed |
| `nfcheck.py` | ≈ 3 min | 33 / 27 normalised / capped (rej); acc all capped |
| `pp2.py` on 93 automata | < 1 min | R equal to `pp.py`'s on all |
| `und16` (28 items) | ≈ 14 min | per item `timeout 70`; two P4 items re-run with a 500 s cap (≈ 4 min each) |

No process left running (checked by `ps` after the last run). lefford not used. The reviewer's scripts and outputs
(`mypp.py`, `mygen.py`, `mkacc.py`, `joinsearch.py`, `diag.py`; `all_mypp.jsonl`, `acc2.jsonl`, `acc2_out.jsonl`,
`aut/acc2_*.json`) are in `probes/prototypes/stage531/review_r69/` (untracked; laptop only, one job at a time under
memguard, nothing left running).

**Kernel names cited, grep-checked** in `CombinatorCalculusPlayground/` (file of definition): `conv_iff_joinable`
(Reachability), `stepsDecidable` (Decidability), `AddressAC.{decidable_of_AC, address_lift, AC, AddrWitness}`,
`C45.{certified_iff_Hacc, joinable_of_Hacc}`, `C43PTwin.ycertified_iff_certified`, `TwinEQ.{st_eq_of_app,
twinCheck_of_twin, FreeTwin.twinPair, FreeTwin.c42_eq_c43_of_R56irreducible, ss_R56reducible}`, `C43P.TwinPair.st_eq`,
`SpineHole.st_ne_34_of_normal`, `TwinOmega.{rhSuf_of_nfTwin1, joinable_iff_Hacc_on_nfTwin1}`, `TwinOmega.Free.{lemmaOmega, omega_eq,
lemmaU'}`, `TwinTowers.{Free.C58, tower_mixed_not_nfTwin1}`, `TwinFinalHit.not_joinable_of_inPStarA_FH`,
`TwinRoute.{certOK_sound, kappa_not_joinable_kCtx}`, `TwinRouteH.{extractH_persist, extractH_at_nf,
not_joinable_multi, not_joinable_of_certOKH, spineC_steps}`, `TwinElim.{lemmaE, elim_iff, lemma2E_0, d0_not_good,
twinLaw_of_twinAt, TwinLaw.one}`, `TwinMH.{mh_headhole_sep, not_joinable_of_steps}`, `TwinMHTheta.theta_family_sep`,
`TwinGK.{c61_gk_iff, cofinal, routeOK_persist, steps_replay}`, `TwinGKCertsCover.c61_le9`,
`TwinInvCerts.{c70, c61_false, t1_rej}`, `TwinInv.{Closed, runs_steps, runs_val, R_of_route, noRoute_of_invOK}`,
`TwinInvSep.{sep_of_elim, sep_of_elim_defer}`, `TwinObstr.{YRule, runs_subst2, no_route_of_yrule, ElimSepInstance,
no_elimSep_of_obstrOK, toY_of_toCtx}`, `TwinObstrCerts.{blocked_*, noDefer_*, b1_rej, elimSep_m6_P3}`,
`TwinKappa.not_C55`, `SpineBottom.{extract_persist, not_joinable_of_extract}`.

---

## 7. Review corrections (Stage 531)

Adversarial review, focused on Proposition PP: 0 blocking, 3 major, 5 minor, 2 nits. All applied by editing; no new
compute beyond the reviewer's. Verdict: **PP is sound as stated** — the reviewer could not break Lemma L, Lemma J or
Proposition PP and believes the argument correct (§4.3, Review); the computational claims reproduce exactly with an
independent checker; the problems are what the controls test, nested twin pairs, and the strength of the ¬AC claims.
The reviewer's independent confirmation:

* **PP soundness** [paper, R69, reviewed once — reviewer could not break it]: Lemma L against the kernel definitions
  (case split complete; arbitrary reductions; sides lifted separately), the twin-law joins of applied copies, Lemma J
  (a position argument on one common reduct, no confluence or residuals), the product as an over-approximation under
  ∃-run nondeterminism. Hypotheses used: τ¹, τ² normal, distinct, non-nested; (M), (C), (Y) for both sides; the twin
  property is not used.
* **PP on the 40 blocked + 28 undecided** [checked in Python, three implementations]: the reviewer's `mypp.py`, written
  from the report's definitions only, agrees with every verdict on all 174 saved automata and the 5 fixture
  certificates, (M), (C), (Y) included (§4.4). So **C72 holds on the 40 instances modulo PP**.
* 240 new H-accepted controls (193 closed): (M), (C), (Y) on all, PP on 0 / 193 — but see m1. A search for a
  cross-generating join over arbitrary non-nested pure-S pairs found none [measured, reviewer] (§4.4).

All reviewer scripts and outputs are kept untracked in `probes/prototypes/stage531/review_r69/`.

| finding | fix |
|---|---|
| m1 the H-accepted controls cannot detect a PP bug: every H-accepted automaton (43 / 43, 193 / 193) accepts a pure term at the root, so (root, root) ∈ R via S / S alone and the y / τ leaves are never exercised; no PP-passing automaton accepts one | §0 (the controls sentence replaced: controls are not soundness evidence; soundness rests on the proof, reviewed once, and three independent implementations), §4.3 Remarks (PP-pass ⇒ L(root) ∩ pure terms = ∅), §4.4 (H-accepted rows annotated; reviewer's 193 controls added; "What the controls test" paragraph), §4.7, §5 item 2 |
| m2 nested twin pairs are outside Lemma J and C73, but the ledger had C73 replacing C71(a) / (b′) / C72 and C47 "for every pair"; for C73^H Lemma J also needs non-nesting across holes and on the same side, so "generalise verbatim" was wrong | Title, §0, §1.2, §1.3, §2 (C47 row; new rows C73^H and **NN, NN^H**; redundancy bullets), §3 intro, §3.2, §3.6 (sufficient set now **{C44′, C73, NN, C73^H, NN^H, Q10}**), §4.7 (C73 ⇒ C47 for non-nested pairs only; open item NN: twin sides never nested, or the nested case handled separately; C73^H stated under NN^H, Lemma L / J generalise under it [paper sketch, not written out]), §5 |
| m3 ¬AC overclaimed: Proposition T has three unwritten gaps; (b) needs a common D for two independently chosen reducts (with v₁, v₂ joined in R_Y); an `AddrWitness` address can read inside a raw τ¹ / τ² copy, which (N) excludes only if every such address passes through a y-position of D | Title, §0, §1.1, §2 (C51 row: "false modulo PP and Proposition T (three unwritten gaps, plus the (N) point the reviewer raises, gap (d))"), §3.1, §3.6 ("very likely" dropped), §4.6 (gap (b) strengthened; gap (d) added; "no finite-address semantics decides RTA #97" dropped — restricted to `AddressAC.AC`'s notion), §5 items 3 and Honest assessment |
| n1 Lemma L's r00 / r000 exclusion is unnecessary: (Y) covers any applied y | §4.2 (the cases handled by (Y) like r0; the `S p q` remark kept as a side note) |
| n2 "two independent implementations agree on 93 automata": `pp2.py` re-checks only R, not (M)(C)(Y), and did not run on the 28 `und16` automata | Labels (three implementations defined), §0, §4.4 (scope of `pp2.py` stated; the reviewer's `mypp.py` on all 174 + fixture), §4.5 |
| n3 §4.6 "some raw copy survives in every reduct, by H-rejection and non-erasure" unlabelled | §4.6: labelled [paper sketch, R69], same argument as the certified ⇔ y-free-reduct sketch |
| n4 the planned `not_joinable_of_pairOK` signature omits normality and non-nesting | §4.3 Remarks, §5 item 1: hypotheses stated (τ¹, τ² normal, distinct, non-nested; Boolean `subterm` test, `NormalForm` by `decide`) |
| n5 C73's random H-rejected 60 / 60 is partly trivial: no pure term in L(root) is necessary for PP, not sufficient; the fraction where the y / τ leaves reach root-relevant states was not given | §3.2 (caveat), §4.4 (H-rejected row), §4.7, §5 item 2 (to be recorded at scale) |
| nit every cited kernel name exists; `AddressAC.AC`, `AddrWitness` as quoted | no change |
| nit nfcheck's 33 normal-form pairs not recomputed (cannot affect PP soundness) | no change |

Status after review: PP soundness [paper, R69, reviewed once — reviewer could not break it]; PP on the 40 blocked and
the 28 undecided (term, pair) instances [checked in Python, three implementations]; **C72 on the 40 instances modulo
PP**; C73 (non-nested pairs), NN, C73^H and NN^H registered; C51 false modulo PP and Proposition T (three unwritten
gaps, plus the (N) point the reviewer raises). No joinable pair found; **RTA #97 open**. Next: PP in the kernel
(Stage 532), with normality and non-nesting as explicit hypotheses.
