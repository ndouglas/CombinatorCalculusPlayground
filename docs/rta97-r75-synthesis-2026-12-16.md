# R75: where RTA #97 stands after Stages 530–541. The reduction as a dependency graph; two one-hole routes (pair product PP and Theorem A* / Lemma B / Proposition N) that split the one-hole residual along twin-freeness; the bottleneck set recomputed (C44′ apart; TT, C77, MH^A, C73^{2NTF} co-equal behind it); C77 implies a pure-S "no cross-generation" statement C78 (Proposition R, C77 ⇒ C78) — the converse C78^len ⇒ C77 is a sketch with a gap (Lemma T's case 3 duplicates holes); uniform one-sided certificates proving C78 for every argument tuple (k ≤ 4) with M values in {2, 6, 9, 10, 11} and per-instance certificates for every pure-argument y-headed term with ≤ 9 leaves except 24 P2 items (Stage 542, synthesis + Task 2; reviewed once, §8)

**Scope.** The Stage 542 brief (R75). Reads R58 and R69 (synthesis format, labels), the recons R70–R74 as corrected by
their reviews, notes §123–§134, STATUS.md, and the kernel files `Universality/{TwinPP, TwinPPA, TwinPStar, TwinLemmaB,
TwinPropN, TwinInvariant*, C45, C43P, CertAut, TwinEQ, AddressAC}.lean`. Every kernel name cited was grep-checked in the
source (§7). Task 1 is the synthesis (§0–§4, §6); Task 2 (§5) is new mathematics and new computation. Code and
artefacts: `probes/prototypes/stage542/` (untracked). Nothing new in Lean. **Reviewed once (§8)**; the reviewer's
scripts and outputs are kept untracked in `probes/prototypes/stage542/review_r75/`.

**Labels** (as R69–R74).
* **[kernel]**: a named Lean theorem, axioms ⊆ {propext, Quot.sound}; [kernel per instance]: a `decide +kernel` instance.
* **[paper, Rnn, reviewed once]**: argued in a recon and adversarially reviewed once; **[paper, R75, reviewed once]**:
  new here and checked line by line by the Stage 542 reviewer. **[paper sketch, R75]**: a sketch with named gaps
  (**[paper sketch, R75, gap]**: an argument the review found broken, gap stated).
* **[as labelled, reviewed once]**: the synthesis graph of §2; the reviewer read every cited kernel statement against
  its arrow (§8).
* **[checked in Python, 2 checkers]**: a finite certificate produced by one program and accepted by an independently
  written checker (here `ucert.py` / `check542.py`), plus semantic controls; not pinned in the kernel.
  **[checked in Python, 2 checkers + reviewer]**: in addition accepted by the reviewer's own checker (`myu.py`).
* **[measured, capped]**: a capped search; a negative says nothing beyond its caps.
* **[conjecture]**.

**Notation.** Terms over {S, y}. A twin pair (τ¹, τ²) is an irreducible arity-1 free-atom twin pair
(`TwinEQ.FreeTwin` + R56-irreducible); P1–P4 are the four kernel pairs (`TwinFamilies`), the eight *sides* their
components. For a side τ_s, τ' = τ^{3−s} = S A B is the *filler*; R_y is the two-rule system S-rule + `y a → A a (B a)`
(`TwinLemmaB.StepY`). For a one-hole C: **TF_s(C)** — no S-reduct of C[y] (y inert) shows τ_s unapplied;
**H_s(C)** — no reduct of the pure filling C[τ^{3−s}] shows τ_s unapplied; **H_s^y(t)** — no R_y-reduct of t shows τ_s
unapplied ("unapplied" = the whole term or a right child, `ArgOcc` / `UOcc`). **(N)**: no node f c with y in f and c
y-free (`TwinPropN.NB`). **2NTF**: ¬TF₁ ∧ ¬TF₂ (both twin sides built unapplied by the context itself). **MV4**: a
side has CertAut M value 4.

---

## 0. Verdict

**The decision question is unchanged: RTA #97 is open, and C44′ is still the statement on which route T stands or
falls, with no proof idea.** What changed since R69 is the one-hole residual. It now has two independent sound
certificate routes, both with kernel soundness theorems, and they **split the one-hole residual along twin-freeness**:

* **Route PP** (Stages 531–535; `TwinPP.not_joinable_of_pairOK` [kernel]): a y-closed tree automaton plus a pair table.
  It needs C73 (completeness) and non-nesting (NN). It certified every 2NTF context tested (the 13 C74 contexts of
  R72) and most of C73's census (74,354 / 76,096 at N ≤ 10, 17,196 / 18,000 sampled at N = 11–13, the remainder
  time-capped unresolved, §2.3); but C73 is a universal regular-completeness statement, its evidence is time-capped
  (R70 m2), and the **8 no-completion instances** (R71 §4) still have no PP certificate.
* **Route A\*** (Stages 536–541): `TwinPStar.theoremAStar` [kernel] reduces non-joinability of an H-rejected C to the
  one-sided pure statement H₁ ∨ H₂; `TwinLemmaB.{lemmaB, lemmaL0, corB1_nest}` [kernel] make H_s a statement about the
  two-rule system R_y on C[y]; `TwinPropN.{propN, corN1, notJoin_of_N}` [kernel] prove **TF_s ⇒ H_s on every
  (N)-context** (any number of holes); `TwinPropN.{lemmaT, propL}` [kernel] localise every remaining failure inside a
  fired y-headed subterm. What is left is **C76 / C77**: TF_s ⇒ H_s off (N). Route A\* can never reach a 2NTF context
  (H_s ⇒ TF_s, `TwinLemmaB.tf_of_h1` [kernel]).

So the one-hole residual is **{C77 (or C76) on contexts with TF₁ ∨ TF₂} ∪ {C73 on 2NTF contexts}**, with NN and the
per-pair hypotheses MV4 / non-nesting / Proposition L's side conditions (i), (ii). This **bypasses C73 on twin-free
and one-side-twin-free contexts** (every H-rejected one-hole context with 9–13 leaves at P1–P4, as far as R74's capped
inert searches see: of 4,035,028 (context, pair) items, 1,551 have one side violated and **0 both**, §3.2), but **not on 2NTF contexts**, where PP is the only known route
(the C74 counterexample family `S (S (S τ¹) (S τ²)) y` is 2NTF and is separated only by PP). It does **not** touch MH's
heterogeneous fillings: Theorem A\* and Lemma P\* are proved for multi-hole contexts with the **same** side in every hole
(`toCtx` sends every hole to one τ), while C44′ produces a different twin pair per hole.

**The sufficient set** {C44′, C73, NN, C73^H, NN^H, Q10} of R69 is still sufficient, modulo the per-pair facts of §3.3,
which R69 left implicit. The new route gives a second sufficient set **{C44′, C77, C73^{2NTF}, TT, MH^A, Q10}**
(§3.5), where C73^{2NTF} is C73 restricted to 2NTF contexts, **TT** (new, C79) is the twin-side typing every per-pair
hypothesis needs, and MH^A is the heterogeneous multi-hole form of the A\* route, unwritten. Neither set is smaller in
kind: each trades a universal regular-completeness conjecture for another universal statement. (C78 is a necessary
consequence of C77 and a pure-S target, not a proven replacement for it: §5.2.) **The bottleneck.** C44′ stands apart
(no proof idea; P(closed in five stages) 0.02, §3.6). Behind it, **TT, C77, MH^A and C73^{2NTF} are co-equal open
items**: the §3.6 guesses do not single out TT over C77 or MH^A. TT differs in kind, not in likelihood: like C44′ it is
an unproved classification of twin pairs (C44′ says the deep-equal region is twin-generated; TT says every twin side has
the shapes on which every per-pair lemma of Stages 531–541 was proved). The one-hole items are **per-instance
certifiable when a certificate is found**, with no completeness: a violation of TF or H is r.e. (BFS), but TF_s and H_s
themselves are only semi-decided by certificates whose completeness is open (the one-sided analogue of C73); only the
per-pair hypotheses (normality, MV4, NN, Pre\*) are decidable (⚠1). The 8 no-completion instances have neither a PP nor
a one-sided certificate and are, as far as the reviewer's capped searches see, twin-free on both sides: they are the
unresolved residual of **both** routes. MH is still two unwritten sketches (§3.4); Q10 is avoidable.

**Task 2 (C77's y-headed case).** (a) **Proposition R** [paper, R75, reviewed once]: at the P1–P4 sides, **C77 implies
C78**, a pure-S statement about twin sides applied to pure arguments ("no cross-generation": if no p_j builds τ_s
unapplied, then τ' p₁ … p_k does not). The converse attempted here, **C78^len ⇒ C77** (C78^len: if τ' p⃗ builds τ_s
unapplied below its root within m steps, some p_j builds it within fewer than m steps), is **not proved** [paper
sketch, R75, gap]: its length bookkeeping fails because Lemma T's case 3 duplicates holes (review M1; a concrete
instance at P1 side 1, §5.2). So C78 is a necessary consequence of C77 and a pure-S target, not a proven
replacement; whether C77's y-headed core reduces to the pure-argument case is open. (b)
**C78 holds uniformly for every argument tuple whose M values lie in {2, 6, 9, 10, 11}** (k ≤ 4, all eight sides; 6,240 uniform
certificates [checked in Python, 2 checkers + reviewer]): {4, 7} is an upward ideal of the pure M algebra, so such arguments never
contain a twin side, and one automaton covers the whole infinite class. (c) **C78, hence C77's y-headed form, holds for
every pure-argument y-headed term y p⃗ with ≤ 9 leaves at all eight sides**, by per-instance certificates
(16,415 of the 16,440 (term, side) items) [checked in Python, 2 checkers; 440 / 440 sampled certificates regenerated
by the reviewer under other hash seeds pass the reviewer's checker], except 24 items at P2 that no completion
strategy closed (bounded check: τ_s never occurs in 2·10⁵–10⁶ reducts of each) and 1 whose argument builds τ_s itself
(§5.4); and for 1,392 designed arguments built from the pieces of τ_s (`S A_s`, B_s, `S X`, Y; §5.4b). Almost every
certificate is **vacuous** (all but 6 of 24,047): τ_s never occurs at all, applied or not, in any reduct of τ' p⃗ for
these arguments. No counterexample. C78 registered [conjecture]; TT registered as C79 [conjecture].

No joinable pair. **RTA #97 open.**

---

## 1. The top of the reduction (unchanged since R69)

**L0** [paper, trivial; R53 §1.1]. RTA #97 holds iff equality = joinability (`conv_iff_joinable` [kernel]) is
decidable; it is decidable if every non-joinable pair has a witness from an r.e. family of sound certificates (run join
search and witness search in parallel; reachability is decidable, `stepsDecidable` [kernel]). Witness families now in the
kernel, each sound and per-instance decidable: address witnesses (`AddressAC.AddrWitness.not_joinable`); reading
certificates (`TwinRoute.certOK_sound`, `TwinRouteH.not_joinable_of_certOKH`); deferred elimination
(`TwinInvSep.sep_of_elim_defer`); **pair-product certificates** (`TwinPP.not_joinable_of_pairOK`); product-free
certificates (`TwinPPA.not_joinable_of_fix`, `not_joinable_of_tab`); **one-sided certificates**
(`TwinPStar.not_joinable_of_oneOK`); **(N)-context certificates** (`TwinPropN.notJoin_of_N`: TF₁ ∨ TF₂ on an
H-rejected (N)-context, a finite S-reduct graph check when the inert graph is finite).

**AC** (C51, twin-free top link; `AddressAC.decidable_of_AC` [kernel]): every non-joinable K-free pair has an address
witness. Status unchanged: false modulo PP (now [kernel]) and Proposition T (a sketch with four gaps, R69 §4.6). The
new one-sided and (N) separations are further non-address witnesses, so L0's witness family already contains
non-address certificates in every route.

**Strata** (route T, R53 / R58 / R69): (S1) signature-different pairs: a finite conflict path [kernel schema]; (S2)
Q10-partial pairs: empty if Q10 [conjecture]; (S3) deep-equal pairs: **C44′** [conjecture] converts them to twin
fillings (C[τ⃗¹], C[τ⃗²]), C multi-hole, hole i filled by the sides of an irreducible arity-1 free-atom twin pair
(τ¹ᵢ, τ²ᵢ), heterogeneous; witnesses transfer back through reducts (`address_lift`, `not_joinable_of_steps`, CR
[kernel]). Per twin filling: H-accepted ⇒ joinable (`C45.joinable_of_Hacc` [kernel]); H-rejected ⇒ not joinable is
**C47** (one hole) / **MH** (several holes).

---

## 2. The dependency graph

### 2.1 Nodes [as labelled, reviewed once]

Open statements (all [conjecture] unless said otherwise):

| node | statement (short) | scope |
|---|---|---|
| **C44′** | deep-equal non-convertible ⇒ convertible to a heterogeneous multi-hole twin filling | all pairs |
| **Q10** | non-34 K-free terms have an hnf (avoidable: fold into C44′) | all terms |
| **C47** | one-hole H-rejected C, twin pair ⇒ C[τ¹], C[τ²] not joinable | per pair |
| **MH** (= C53) | multi-hole H-rejected, heterogeneous fillings ⇒ not joinable | per hole family |
| **C73** | PP-completeness: every H-rejected one-hole C has an (M)(C)(Y) automaton with (PP), non-nested pairs | per pair |
| **C73^H** | multi-mark PP-completeness, under NN^H | per hole family |
| **NN** | twin sides never nested | all twin pairs |
| **NN^H** | no side of hole i equal to or a subterm of a side of hole j | hole families |
| **C75** | H-rejected, twin-free (TF₁ ∧ TF₂) C ⇒ H₁ ∨ H₂ | T / U / V pairs |
| **C76** | H-rejected C: TF_s ⇒ H_s, each s | P1–P4 (stated), any MV4 non-nested pair |
| **C77** | every {S, y}-term t: TF_s(t) ⇒ H_s^y(t) (no H-rejection, any number of holes) | P1–P4 |
| **C78** (new, §5) | pure p⃗: τ' p⃗ builds τ_s unapplied only if some p_j builds it (C78^len, the stronger "strictly faster" form, appears only in §5.2's broken sketch) | P1–P4 |
| **TT** = **C79** (new, §3.3) | every irreducible arity-1 free-atom twin side is `S A B` with A ≠ S, sides non-nested, and (i), (ii) of Proposition L hold | all twin pairs |
| **MH^A** (new name, §3.4) | the A\*-route for heterogeneous multi-hole fillings (heterogeneous Lemma P\*, heterogeneous Theorem A\*, C76^H) | hole families |
| **Prop. T** | blocked ⇒ no address witness (¬AC modulo PP) | [paper sketch, R69], 4 gaps |

Retired, refuted or superseded (no longer on any route): C42 / C43 per pair (≡, [kernel]); C45 [kernel]; C49, C61
(refuted [kernel] `TwinInvCerts.c61_false`); C55 (refuted [kernel] `TwinKappa.not_C55`); C58, C60 [kernel]; C67 (refuted);
C68 (refuted modulo N1); C70 [kernel]; C71(a), C71(b), C71(b′), C72 (C71(b) refuted as stated; C72 [kernel] on the 40 known
blocked instances, `TwinPPCertsB1–B10`; the C71 family is superseded by C73 / C77 and is on no route); **C74 refuted**
[kernel] (`TwinPStar.c74_P1234`: every automaton with (M) violates A₁ and A₂ on `S (S (S τ¹) (S τ²)) y`); C57 / C59 / C63 /
C64 / C65 / C66 needed only by reading-based certificates, i.e. only by MH as long as MH stays in reading form (R69
§2); C48 / C50 / C54 / C56 / C62 / C67′ / C69 moot.

### 2.2 Arrows

Each arrow "X ⇐ Y" means Y (with the listed side facts) implies X. Label, then the kernel name if any. **⚠** marks an
arrow that is weaker than it is commonly cited as (§4 discusses each). Reviewed once: every kernel name and every
[kernel] arrow was read against its Lean statement and hypotheses; none is weaker than drawn (§8).

```
RTA #97 decidable
  ⇐ L0 + every non-joinable pair has an r.e. sound witness              [paper, trivial; conv_iff_joinable, stepsDecidable]
  ⇐ (S1) ∧ (S2) ∧ (S3)
      (S1) signature-different: finite conflict path                     [kernel schema; general paper R33]
      (S2) ⇐ Q10                                                         [conjecture]
      (S3) ⇐ C44′ ∧ C47 (every twin pair) ∧ MH                           [paper; transfer: address_lift,
                                                                           not_joinable_of_steps, CR]          ⚠1
C47 (pair) on H-accepted C: joinable, so C47 is vacuous there           [kernel: C45.joinable_of_Hacc]
C47 (pair) ⇐ PP route:  C73(pair) ∧ non-nested(pair)                     [kernel: TwinPP.not_joinable_of_pairOK
                                                                           (hyps: K-free, normal, τ¹ ≠ τ²,
                                                                           ¬PSub both ways)]
C47 (pair) ⇐ A* route, split by twin-freeness:
   on C with TF₁ ∨ TF₂:  C76(pair, C)  ∧ MV4(pair)                       [kernel: TwinPStar.theoremAStar(₂)
                                                                           (hyps K-free, normal, mv 4, Hacc = false);
                                                                           C76 gives H_s from TF_s]          ⚠2
   on 2NTF C:            C73(pair, C) (PP) — A* cannot apply              [kernel: TwinLemmaB.tf_of_h1 (H ⇒ TF)]   ⚠3
C76 on (N)-contexts (incl. right-spine F₁(⋯(F_k y)), any number of holes)
                                                                         [kernel: TwinPropN.corN1, notJoin_of_N
                                                                           (hyps PSide, ofT = S A B, ¬GSub both ways);
                                                                           corN1_P1–P4, corN2_P1–P4, c75_rs_P1–P4]  ⚠4
C76 on frozen contexts                                                   [kernel: TwinLemmaB.propFStar;
                                                                           TwinPropN.propFStar_L]
C76 ⇐ C77                                                                [paper, R74, reviewed once; uses kernel
                                                                           corB1_nest (non-nesting)]
C77 ⇔ C77 on y-headed terms y u⃗                                          [⇐: kernel TwinPropN.propL + lemmaT (sides
                                                                           (i), (ii): condsOK_pairs, preStar_shape);
                                                                           ⇒ and the TF transfer: paper, R74]
C78 ⇐ C77                                                                [paper, R75, reviewed once: §5.2]
(C77 ⇐ C78^len: attempted, NOT proved; on no route)                      [paper sketch, R75, gap: Lemma T case 3
                                                                           duplicates holes, §5.2 (review M1)]
C78 on M-values in {2,6,9,10,11}, k ≤ 4; C78 on pure-argument terms ≤ 9 leaves, 24 P2 items open   [checked in Python, 2 checkers + reviewer: §5.3–5.4]
C75 ⇐ C76                                                                [paper, R73, reviewed once: TF₁ ∧ TF₂ ⇒ H₁ ∧ H₂]
H_s ⇔ no R_y-reduct of C[y] shows τ_s unapplied                          [kernel: TwinLemmaB.corB1_nest (non-nesting)]
H_s ⇔ no reduct of C[τ^{3−s}] matches the finite pattern Π(τ_s)          [kernel: TwinLemmaB.h1_iff_pi, pre_finite]
Lemma P*: every reduct of C[τ] shows τ unapplied (H-rejected, τ MV4)     [kernel: TwinPStar.lemmaPStar]
MV4(pair) ⇐ both sides of shape S A B with A ≠ S                          [paper, R75, reviewed once: §3.3; a 40×40
                                                                           table fact, recomputed from `mrows`]
MV4, non-nesting, (i), (ii) at P1–P4                                     [kernel: pside_all, nn_P1–P4, condsOK_pairs,
                                                                           preStar_shape]
non-nesting for T(X), U(X), V(X)                                         [paper + checked in Python, bounded |X| ≤ 12
                                                                           (R70 to 11; this stage to 12, §3.3)]
MH (heterogeneous) ⇐ C73^H ∧ NN^H                                        [paper sketch, R69: Lemma L / J multi-mark
                                                                           not written]                       ⚠5
MH (homogeneous: one pair, one side per filling)
   ⇐ C76 (multi-hole form) / C77 on that context                         [kernel: theoremAStar is multi-hole;
                                                                           corN1 multi-hole on (N); C77 gives the
                                                                           multi-hole H via corB1_nest]
MH (heterogeneous) ⇐ MH^A                                                [paper sketch, R75 §3.4]             ⚠5
¬AC ⇐ PP on b1 / P1 ∧ Proposition T                                      [PP kernel; Prop. T paper sketch, 4 gaps]
```

### 2.3 What changed since R69 (Stages 532–541)

| item | R69 | now | where |
|---|---|---|---|
| PP soundness (Lemmas L, J, Proposition PP) | paper, reviewed once | **kernel** (`TwinPP.lemmaL`, `lemmaJ`, `not_joinable_of_pairOK`) | §125 |
| C72 on the 40 blocked instances | modulo PP | **kernel** (`TwinPPCertsB1–B10`) | §125 |
| C73 evidence | 40 + 60 + 28 | 74,354 / 76,096 census N ≤ 10, 17,196 / 18,000 sampled N = 11–13, 61,980 N = 11 census certificates; time-capped unresolved (R70 m2) | §126, §127, §129 |
| Ω (3,476 instances) | 160 separated | **all separated** (PP 3,392 incl. 619 R71 + deferred elimination 50 + earlier) [checked in Python / kernel for subsets] | §127 |
| the 8 no-completion instances | — | separated **only** by deferred elimination [checked in Python, Stage 530 checker]; no PP, no one-sided certificate; twin-free on both sides as far as the reviewer's capped searches see (inert BFS cap 100,000, H BFS cap 30,000) | §127, §131 |
| purity / sterility, PS′, Proposition F | — | paper, reviewed once; Lemma M, Proposition A **kernel** (`TwinPPA`) | §126, §128 |
| C74 (A-completeness) | — | registered (R71), **refuted** [kernel] `c74_P1234` | §129, §130 |
| Lemma P\*, Theorem A\* | — | **kernel** (`lemmaPStar`, `theoremAStar`) | §130 |
| Lemma B, Pre\* finite, Lemma L₀, Cor. B1, F\* | — | **kernel** (`TwinLemmaB`) | §132 |
| C75, C76, C77 | — | registered (R72, R73, R74); **C75 / C76 kernel on (N)-contexts** (`corN1`, `c75_rs_P*`) | §129–§134 |
| Lemma T, Proposition L | — | **kernel** (`lemmaT`, `propL`) | §134 |
| non-vacuous one-sided separations | — | 8 persistent `S (S A_s) (S S S y) B_s` [kernel `nv_*`] | §134 |
| C44′, Q10, NN (general), MH (uniform), Prop. T | open | **unchanged** | — |

---

## 3. Bottlenecks

### 3.1 What a decision of RTA #97 needs, given everything proved

Route T needs, in addition to the kernel facts: **C44′** (the deep-equal region is twin-generated), **Q10** (or C44′ in
its Q10-free form), and for every twin pair that C44′ can produce: **C47** and **MH**. Since C44′ does not say which twin
pairs occur, C47 and MH are needed **for every irreducible arity-1 free-atom twin pair**, not just P1–P4 — and every
per-pair lemma since Stage 531 is proved under per-pair hypotheses (normal, K-free, non-nested, MV4, S A B shape,
Proposition L's (i), (ii)) that are checked only at P1–P4 (kernel) and argued for T / U / V (non-nesting, bounded). This
is the single most under-stated dependency of the current ledger (⚠2–⚠4).

### 3.2 The R69 set {C44′, C73, NN, C73^H, NN^H, Q10} against the new route

* **C73.** The A\* route **replaces C73 on every one-hole context with TF₁ ∨ TF₂** by C77 (or C76, the weaker
  H-rejected form), and on (N)-contexts and frozen contexts it needs nothing (kernel). It **does not replace C73 on
  2NTF contexts**: there H₁ and H₂ fail (`tf_of_h1`), so Theorem A\* has nothing to say, and Lemma J's alignment (PP) is
  the only known argument. Measured, none found at ≤ 13 leaves: in R74's hunt records (every H-rejected one-hole
  context with 9–13 leaves × P1–P4, 4,035,028 (context, pair) items) **no (context, pair) item is 2NTF**. This says
  little about rarity: the known 2NTF family `S (S (S τ¹) (S τ²)) y` starts at |τ¹| + |τ²| + 5 ≥ 24 leaves. One side
  is violated on 1,551
  items (6, 42, 245, 1,228 at N = 10, 11, 12, 13, and 30 more in other rows of `out1`) [measured, capped: a violation is exact, its
  absence is capped at R74's inert caps; `ntf2.py` on `stage540/out1`, `out12`, `out14`]. 2NTF is nevertheless infinite
  (every C74 context
  `S (S (S τ¹) (S τ²)) y` and its wrappers), so **C73^{2NTF}** (C73 restricted to 2NTF contexts) stays. Its evidence:
  PP certifies all 13 C74 contexts tested in R72 (17–732 transitions) [checked in Python, kernel-faithful, 3 checkers].
* **NN.** Not bypassed: the A\* route uses non-nesting twice (`corB1_nest` for H_s ⇔ the R_y form; Proposition N for
  τ_s ∉ Sub(A) ∪ Sub(B)). Theorem A\* itself does not.
* **C73^H, NN^H.** Not bypassed (§3.4).
* **Q10.** Unchanged.
* **C44′.** Unchanged; nothing since R69 touches it.

**Answer to the brief's question** ("does C77 + twin-freeness replace C73 on twin-free contexts? what covers
non-twin-free contexts?"): yes on TF₁ ∨ TF₂ (one twin-free side is enough, because Theorem A\* is one-sided); a context
that is non-twin-free on one side only is still covered through the other side. On 2NTF contexts nothing but PP
(C73^{2NTF}) is known. A context with ¬TF_s on side s is not a C76 counterexample at side s (C76 is an implication), but
it makes that side useless for Theorem A\*.

### 3.3 TT (C79): the twin-side typing every per-pair lemma silently uses [conjecture, new]

> **C79 (TT).** Every side τ of an irreducible arity-1 free-atom twin pair (τ¹, τ²) (`FreeTwin`, R56-irreducible) is
> of the form `S A B` with A ≠ S; the two sides are not nested; and Proposition L's (i) (every proper subterm of τ_s
> has ≤ |τ^{3−s}| leaves) and (ii) (every element of Pre\*(τ_s) is `S X Y`) hold.

* **MV4 follows from the shape** [paper, R75, reviewed once; a finite table fact]: on pure values, M(S, a) ∈ {2, 6, 7, 11}
  with 2 only for a = S (value 0), and rows 6, 7, 11 of the M table are constantly 4 on pure values (not on all 40
  columns) (`probes/prototypes/stage542/mv.py` prints the pure 8 × 8 table). So M(S A B) = 4 whenever A ≠ S.
  `TwinEQ.ss_R56reducible` excludes pairs with **both** sides `S S b` only for `NfTwin1` pairs (a common normal form),
  not for `FreeTwin` in general; the TwinEQ.lean header says explicitly that sides `S` or `S u` are not excluded, and
  one-sided `S S b` is not excluded either.
* **Evidence**: R54's census (all 10 primitive pairs ≤ 16 leaves are `S a b` with σ ∈ {23, 24, 25}); the three
  families T / U / V (P1–P4 among them), non-nesting for |X| ≤ 11 [paper + checked in Python, bounded, R70], (i) by
  leaf count for T(X) [paper, R75: |τ¹| = |X| + 7, |τ²| = 2|X| + 9; largest proper subterms max(5, |X| + 2) (in τ¹)
  and |X| + 5 (in τ²)]; (ii) at the eight sides in the kernel (`preStar_shape`); **all five facts (shape, MV4, non-nesting,
  (i), (ii)) hold on both sides of T(X), U(X) and V(X) for every pure X with ≤ 11 leaves (3 × 23,714 instances, and with ≤ 12 leaves below; the
  constructors match `TwinFamilies.lean` and reproduce P1–P4 at X = S, S S)** [checked in Python, `tt_T.py`,
  `tt_T8.txt`, `tt_UV8.txt`, `tt_TUV9.txt`, `tt_TUV11.txt`; Pre\* by backward BFS, finite on all]. At |X| = 12 the 20,000-term Pre\* cap left 22 + 3 + 22
  instances undetermined (`tt_TUV12.txt`); rerun at |X| = 12 with a 300,000-term cap, **all 3 × 58,786 pass**
  (`tt_TUV12b.txt`). So the five facts hold on T / U / V for every pure X with ≤ 12 leaves. So TT's per-pair facts are not the issue inside the known families; TT is about
  pairs outside them. R54's open question "do finitely many
  families cover all primitive pairs?" is the strong form of TT.
* **Where it is used**: Lemma P\* / Theorem A\* (MV4), Proposition N and Corollary N1 (non-nesting, `ofT τ = S A B`),
  `corB1_nest` (non-nesting), Proposition L and therefore the C77 ⇔ y-headed reduction and §5.2's sketch ((i), (ii)),
  PP (non-nesting). Without TT, route A\* and route PP are both proved only for the pairs on which these finite facts
  are checked.
* **Why it is separate from NN.** R69 registered NN alone because PP needs only non-nesting. The A\* route needs more
  (MV4, shape, (i), (ii)); TT bundles them. NN ⊂ TT.

### 3.4 MH after Stages 532–541, and MH^A

* **Kernel already multi-hole.** `TwinPStar.lemmaPStar` / `theoremAStar`, `TwinLemmaB.corB1_nest`, `TwinPropN.corN1` /
  `notJoin_of_N` take any `C₀ : GT Nat` and `toCtx` sends **every** hole to the same τ: they cover multi-hole contexts
  filled **homogeneously** (one pair, side s in every hole on one side, side 3−s in every hole on the other).
* **C44′ produces heterogeneous fillings** (a different pair per hole). The A\* route for them, **MH^A**
  [paper sketch, R75, reviewed once]: (a) *heterogeneous Lemma P\**: if every filler has M value 4, the marked lifting
  into the 40-state M automaton goes through with one mark for all holes (the y-rule of δM depends only on the M value
  of the filler, `M_row1_row4`), so every reduct of C[τ⃗] shows **some** τᵢ unapplied — a multi-substitution form of
  `TwinPP.lemmaL` is needed (not written); (b) *heterogeneous Theorem A\**: if no reduct of C[τ⃗²] shows any τ¹ᵢ unapplied,
  the fillings are not joinable; (c) *C76^H*: TF (for the set {τ¹ᵢ}) ⇒ H^H, through an R_y system with one y-rule per
  hole kind (Proposition N's proof is local to each node and extends verbatim to several y-rules [paper sketch]).
  **Gap**: if τ¹ᵢ = τ²ⱼ for two holes (a side shared by two pairs: chains a ~ b ~ c of twins), H^H fails trivially on
  both sides, so MH^A needs a cross-hole disjointness hypothesis of NN^H type (NN^H read with equality, as in §2.1;
  the reviewer confirmed the gap is real and covered so); and 2NTF^H needs C73^H.
* **So MH's open content is the same in both routes** — a multi-hole completeness statement plus a cross-hole
  non-nesting / disjointness item — but MH^A's completeness statement (C76^H) is the one-sided, non-regular one.

### 3.5 Two sufficient sets

* **R69 / PP set**: {C44′, C73, NN, C73^H, NN^H, Q10} + the per-pair facts PP uses (normal, K-free, non-nested: NN ⊂
  TT). Still sufficient.
* **A\* set (new)**: {C44′, Q10, TT, C77, C73^{2NTF}, MH^A with C76^H, C73^{H,2NTF}, NN^H}. Sufficient modulo the
  unwritten MH^A sketch. C77 stays the member: C78 is a necessary consequence of C77 (Proposition R) and a pure-S
  target, not a proven replacement (the converse is a sketch with a gap, §5.2).
* **Minimal open core common to both**: {C44′, TT (⊇ NN), a one-hole completeness statement, a multi-hole
  completeness statement, a cross-hole non-nesting item, Q10}. The two routes differ only in which completeness
  statements fill the two middle slots. **The bottleneck**: C44′ stands apart (no proof idea, 0.02 in §3.6); TT, the
  one-hole completeness statement (C77 here, C73 in the PP set), MH^A / the multi-hole statement and C73^{2NTF} are
  co-equal open items behind it — §3.6 does not single out TT over C77 or MH^A. TT and C44′ are both classification
  statements about twins on which the rest of the twin layer is conditional; that is a difference in kind, not in
  likelihood.

### 3.6 Probabilities (honest guesses, not computed): P(true) / P(closed in five stages)

| item | P(true) | P(closed, 5 stages) | comment |
|---|---|---|---|
| C44′ | 0.45 | 0.02 | unchanged since R58 |
| TT (C79) | 0.6 | 0.1 | the shape part may fail for exotic primitive pairs (`S u` sides are not excluded in Lean); a census to 18–20 leaves would test it |
| C77 / C78 | 0.7 | 0.15 | every certificate found is vacuous (τ_s never occurs), which suggests a structural reason; no proof idea for value-4 arguments |
| C73^{2NTF} | 0.85 | 0.2 | 2NTF contexts are literal-twin contexts; a uniform PP family for `S (S (S τ¹) (S τ²)) y`-like wrappers looks feasible |
| C73 (full) | 0.55 | 0.05 | as R69; the 8 no-completion instances unresolved |
| MH^A | 0.7 | 0.1 | sketch; needs multi-substitution Lemma L and the shared-side gap |
| Q10 | 0.9 | 0.03 | avoidable |

---

## 4. Adversarial notes: arrows weaker than commonly cited

* **⚠1 (S3) needs C47 for every twin pair C44′ can produce**, not for P1–P4. Every "[kernel] at P1–P4" result is per
  pair; the route needs TT (§3.3) or per-pair certificates generated on the fly. The latter is fine for a decision
  procedure (per-instance checks are decidable) **only if** the per-pair hypotheses are themselves decidable for the
  pairs that occur — they are (normality, subterm tests, M value, Pre\* by `pre_finite`) — but then the route also needs
  the C47 conjectures for all those pairs, and the evidence is for P1–P4 only.
* **⚠2 Theorem A\* needs MV4 and H-rejection; C76 / C77 are stated at P1–P4.** The C76 / C77 hunts (R74) and every
  certificate of §5 are at the eight sides. "C76 holds on right-spine contexts" is kernel for **every** pair satisfying
  `PSide` + non-nesting + `ofT τ = S A B` (`notJoin_of_N`), which is more than R74's "P1–P4" wording — but at present
  those hypotheses are discharged only at P1–P4 (`corN1_P1–P4`).
* **⚠3 "C75 / C76 make PP unnecessary" is false**: 2NTF contexts are outside the A\* route by `tf_of_h1`, and the C74
  counterexample is one. Also, C75 as stated (R72) covers only TF₁ ∧ TF₂; the one-side-twin-free contexts need C76 (or
  C77), not C75.
* **⚠4 "C75 and C76 proved on right-spine contexts" is kernel only through Corollary N2's M closure** (`rs_rejected`),
  one-hole; for multi-hole (N)-contexts H-rejection must be checked separately (`notJoin_of_N` takes `Hacc = false` as
  a hypothesis).
* **⚠5 MH** has two sketches (multi-mark PP, MH^A); neither is written; both need a cross-hole non-nesting item. The
  kernel population certificates (R63, 24,288 + 74,520) are per certificate and modulo Python placement lists.
* **C72 [kernel]** is for the 40 known blocked instances only; C71(b′) (that blocked ∪ eliminable covers Ω) was never
  settled and is now off-route.
* **"All 3,476 Ω instances separated"** (R71): PP certificates [checked in Python, kernel-faithful, 2–3 checkers] for
  most, kernel pins for subsets (Stage 535: 254 of 647), deferred elimination [checked in Python, Stage 530 checker] for
  50 — not "kernel".
* **C73's census numbers are time-capped upper bounds** on the unresolved share (R70 m2); the unresolved items are
  separated by other certificates (C61 routes), so none is a joinable candidate, but none is a PP data point either.
* **One-sided certificates are almost all vacuous** (R72–R74): τ_s never occurs. Only the 8 persistent
  `S (S A_s) (S S S y) B_s` instances exercise "τ_s present but always applied" beyond one reduct [kernel `nv_*`]. The
  Task 2 certificates of §5 are all vacuous too.
* **¬AC** remains "modulo Proposition T (four gaps)"; nothing since R69 closed a gap.
* **Head-first, the activation lemma, C77's y-headed equivalence (⇒ direction)** are [paper, R74, reviewed once], not
  kernel (§134 "Not formalised").
* **Proposition R is one-directional** (review M1): C77 ⇒ C78 is proved; C78^len ⇒ C77 is a sketch whose length
  bookkeeping fails (Lemma T's case 3 duplicates holes). "C77's open core is exactly the pure-argument case" is not
  established; C78 is a necessary condition, not a known sufficient one.

---

## 5. Task 2: C77's y-headed case

### 5.1 Where C77 stands (R74 as corrected, §134)

By Proposition N (kernel), a counterexample t to C77 violates (N); by Lemma T and Proposition L (kernel, at the eight
sides), the violation happens strictly inside a fired y-headed subterm U = y u₁ … u_k of an inert reduct of t; by
head-first [paper, R74], after the head step U's reducts are reducts of A u₁ (B u₁) u₂ … u_k. The open core is a
y-headed U with a y-free argument.

### 5.2 Proposition R: C77 implies a pure-argument statement C78 [paper, R75, reviewed once]; the converse is a sketch with a gap [paper sketch, R75, gap]

> **C78** [conjecture, new]. At each of the eight P1–P4 sides τ_s, with τ' = τ^{3−s}: for all pure p₁, …, p_k (k ≥ 1), if
> no p_j has a reduct showing τ_s unapplied (the root counts), then no reduct of τ' p₁ … p_k shows τ_s unapplied.
>
> **C78^len.** For all pure p⃗ and m ≥ 1: if τ' p⃗ ⟶^m w and τ_s is unapplied strictly below the root of w, then some p_j
> reaches, in fewer than m steps, a term showing τ_s unapplied (the root counts).

C78 is C77 restricted to y-headed terms whose arguments are all y-free (for such U, R_y-reducts of U are the images of
reducts of τ' p⃗ under L₀, and TF_s(y p⃗) says exactly that no p_j shows τ_s). C78^len ⇒ C78: a violation strictly
below the root is excluded by C78^len directly; a reduct of τ' p⃗ *equal* to τ_s (the root case, outside C78^len) is
excluded by (ii), since τ' p⃗ has an S-spine with ≥ 3 arguments while Pre\*(τ_s) ⊆ `S X Y`. C78 has no y, no rule other than S and no H-rejection: it says that a twin side, applied to pure material,
never manufactures its twin unapplied unless the material does so by itself.

> **Proposition R.** At the eight P1–P4 sides: **C77 ⇒ C78** [paper, R75, reviewed once].
>
> *Attempted converse, not proved:* C78^len ⇒ C77 [paper sketch, R75, gap: see *Gap* below].

*Proof of C77 ⇒ C78.* Apply C77 to t = y p⃗ and use L₀ (`TwinLemmaB.lemmaL0`) and `uocc_sub_iff` (non-nesting):
TF_s(y p⃗) ⇔ no p_j shows τ_s (S-reducts of y p⃗ only reduce inside the p_j), and H_s^y(y p⃗) ⇔ no reduct of τ' p⃗
shows τ_s. ∎

*Sketch of the attempted converse (broken at (2)).* Suppose C77 fails at side s and pick a counterexample t (TF_s(t), and some R_y-reduction ρ of t shows
τ_s unapplied) with the **length L of ρ minimal over all counterexamples**. Apply Lemma T (`TwinPropN.lemmaT`) to ρ:
v = K[T⃗], v° = K[U⃗] an inert S-reduct of t, each U_i = y u⃗ (k ≥ 1) with U_i ⟶*_{R_y} T_i. Two observations about the
construction in Lemma T's proof (R74 §1.1): (1) a hole is created only by a y-step at its root (case 2) or by extending a
hole whose head already fired (case 4), so **every hole's reduction U_i ⟶* T_i contains the head y-step of U_i**; (2)
the reduction U_i ⟶* T_i can be chosen to use **at most as many steps as ρ spends inside region i** — in case 2 reduce
the absorbed holes inside a° first (U = y a° ⟶* y a) and then fire the head (no duplication); in case 4 reduce U_i and
the absorbed argument holes first, then make the one S-step; every step of ρ is attributed to at most one region, so
the reduction lengths L_i satisfy L_i ≤ L. **[False as stated: see *Gap*.]**
Now the unapplied τ_s of v lies (a) in K outside all holes, so v° shows it
and TF_s(t) fails — impossible; (c) at a hole root or (d) strictly containing a hole — impossible by Proposition L's
side conditions (i), (ii) (`TwinPropN.propL`, `condsOK_pairs`, `preStar_shape`); or (b) strictly inside some T_i. In
case (b), substitute τ' for y: by L₀ the reduction U_i ⟶^{L_i} T_i maps step for step (an S-redex of v[τ'] is the image
of an S-redex of v or the τ' c redex of a y-step, since A and B are normal and the head S of a substituted τ' can only
head the pattern τ' c) to τ' p⃗ ⟶^{L_i} T_i[τ'] with p_j = u_j[τ'], and τ_s stays unapplied strictly below the root
(τ_s is y-free and non-nesting). C78^len gives some p_j and a reduction of p_j of length m′ < L_i (with L_i ≤ L only by the false (2)) showing τ_s
unapplied; by L₀ again, u_j has an R_y-reduction of length m′ showing τ_s unapplied. But u_j sits in argument position in
v°, an inert reduct of t, so TF_s(u_j) holds (an inert reduct of u_j showing τ_s, placed in v°, would show it in an
inert reduct of t, the root of u_j being a right child). So u_j would be a counterexample with a shorter violating
reduction — **if** m′ < L, which needs L_i ≤ L. (No ∎: the argument breaks at (2).)

*Gap (review M1).* Lemma T's case 3 (an S-step in K) **duplicates holes**: in the kernel, `proj_step`'s `S` case
returns `.app (.app ha hc) (.app hb hc)`, using `hc` twice. When a later y-step absorbs both copies (`proj_absorb` with
`proj_stepsY`), the new hole's reduction reduces each copy separately, so a step of ρ made before the duplication is
counted once per copy. Concrete instance at P1 side 1 (τ' = twin₂ = S A B, A = `S S (S S S)`), t = `y (S S S (y S))`:
ρ = (1) `y S → A S (B S)` (the inner hole H); (2) `S S (S S S) S (B S) → S S (S S S S) (B S)` (inside H, so L_H = 2);
(3) `S S S c → S c (S c)` (a K-step, duplicating H); (4) the outer y fires. So L = 4, but Lemma T's hole is
U = `y (S (y S) (S (y S)))`, whose reduction has 2 + 2 + 1 = **5 > L**. Nesting k duplications gives L_i ≈ 2^k L_H with
L ≈ L_H + k + 1. In case (b), C78^len then yields m′ < L_i, which need not be < L, and the minimality contradiction is
not reached. Possible repairs (not attempted): take each hole at the ancestor of its y-node, so that ρ restricted to its
descendants has length ≤ L (arguments added later by case 4 must be handled); or state C78^len with the unshared
measure that Lemma T actually produces, on both sides.

*What survives.* C77 ⇒ C78, so C78 is a necessary condition for C77 and a pure-S target (a counterexample to C78
refutes C77); the localisation to y-headed holes (kernel); cases (a), (c), (d) of the sketch (`proj_noHole`,
`proj_occ`) and the TF_s(u_j) transfer (an argument of a y-spine is a right child), all checked by the reviewer; and, as
a **heuristic only**, the picture that y-containing arguments are absorbed by an induction. Whether C77's open core is
exactly the pure-argument case is **open**. C78 is also the natural statement behind R74's observations that every
H_s violation in the `X y` hunt had X building τ_s alone and that generic (inert) arguments never build τ_s.

*Weak points.* The main one is the *Gap* above. Beyond it: `lemmaT` gives `Proj` without lengths, so any repaired
converse needs a length-indexed `Proj` in the kernel. The step-for-step form of L₀ is true and is read off the kernel
proof (`lemmaL0` is stated with `Steps`, but each step maps to exactly one `StepY`, `stepY_of_step` /
`step_of_stepY`; checked by the reviewer). C78^len is strictly stronger than C78; whether C78 (or any length form)
implies C77 is open.

### 5.3 C78 for every argument tuple (k ≤ 4) of M values in {2, 6, 9, 10, 11} (value 0, the term S, excluded) [checked in Python, 2 checkers + reviewer; the class argument paper, R75, reviewed once]

**The ideal.** On the eight pure M values {0, 2, 4, 6, 7, 9, 10, 11} the CertAut table has M(4, ·) = M(7, ·) = 4 and
M(·, 4), M(·, 7) ∈ {4, 7} (`mv.py`): **{4, 7} is an upward ideal** — a pure term with a subterm of value 4 or 7 has value
4 or 7. Every twin side has M value 4 (`mv_sides` at P1–P4). So a pure p with M(p) ∈ V₀ = {0, 2, 6, 9, 10, 11} never
contains a twin side anywhere, in any reduct (M is a reduction invariant); TF holds for it automatically. The class is
infinite but thin (Fibonacci growth: 377 of 2,674,440 pure terms with 15 leaves; `cls.py`); it contains the chains
`S S S`, `S S (S S S)`, … (value 9) and `S (S S S)`-like terms (value 11).

**Uniform certificates** (`ucert.py`). One automaton per (side, k, value tuple m⃗) for the start term τ' z₁ … z_k whose
leaves z_i are **abstract states** ('m', m_i): the automaton contains the M sub-automaton on V₀ (S ↦ the S state,
(s_a, s_b) → s_{M(a, b)} whenever a, b, M(a, b) ∈ V₀), so by the ideal property **every** pure p of value m_i runs into
('m', m_i). Completion as R73's `tac` (exact states for small terms and for the subterms of both sides; depth-K
truncation with M labels above; for every redex match add the canonical contractum transitions). The checker
`check542.py` (independent code) verifies (C) closure under S-steps on every redex match, (M) a run of the start term into
the root, (Msub) the M sub-automaton, and (A) no run state of τ_s is ever a right child and the root is not one. Then,
for every p⃗ of those values, τ' p⃗ runs into the root, every reduct does (closure, as in `TwinPStar.not_joinable_of_oneOK`'s
soundness), and no reduct shows τ_s unapplied.

**Result.** All eight sides, k = 1, 2, 3, 4, every m⃗ ∈ {2, 6, 9, 10, 11}^k (value 0 is the single term S, covered in
§5.4): **6,240 / 6,240 certificates close at L = 6, K = 1 and pass the checker** (k ≤ 3: 1,240, up to 1,129
transitions, `uni.jsonl`, `uni_check.txt`; k = 4: 5,000, up to 2,639 transitions, `uni4.jsonl`, `uni4_check.txt`). All are **vacuous**: τ_s has no run state, i.e. τ_s does not even occur, applied or not.
The reviewer's own checker (`myu.py`) accepts all 6,240. **Not covered**: tuples that mix S (value 0) with V₀ values —
an infinite class (e.g. τ' S p with M(p) = 9) that neither the uniform certificates (V₀ ∖ {0} only) nor §5.4 (beyond 9
leaves) cover.

**Controls** [checked in Python]. (i) Negative: for each of the eight sides the start term `S z (S A_s) B_s` (z an
abstract value-9 leaf), which reduces to z B_s τ_s, completes and **fails** (A) in 8 / 8 (`ctl542.py`). (ii) Semantic,
k = 1: for 5 certificates and every concrete pure p ≤ 10 leaves of the leaf's value (154 terms), BFS of τ' p (≤ 1,500
terms each, 132,673 reducts): the root is a run state of every reduct and τ_s is never unapplied. (iii) Semantic, k = 2:
32 certificates × 12 concrete argument pairs ≤ 8 leaves, 145,693 reducts: same (`ctl2.py`). (iv) Semantic, k = 3, 4:
24 random certificates × 6 random concrete tuples ≤ 7 leaves, 75,439 reducts: same (`ctl5.py`).

**Consequence** [paper, R75, reviewed once]: C78, hence (by L₀ and non-nesting) C77's statement for the y-headed term
y p⃗, holds at all eight sides for **every** pure argument tuple of length ≤ 4 with values in V₀ ∖ {0} = {2, 6, 9, 10, 11} — the first proof of
C77 on an infinite class of y-headed terms with y-free arguments (the open core; such terms violate (N)). It is a thin
class; the content of C78 is in values 4 and 7.

### 5.4 C78 for every pure-argument y-headed term with ≤ 9 leaves, except 24 P2 items [checked in Python, 2 checkers + reviewer]

`w542.py` (lefford, run F): for every y-headed term y p₁ … p_k with pure p's and N leaves (N = 2 … 9, every shape,
k = 1 … N − 1) and every side, a one-sided certificate for the pure start term τ' p⃗ by the same completion with concrete
leaves (strategies (L, K) = (12, 1), (6, 1), (16, 1), (8, 2), 15 s each), checked by `check542.py`; items without a
certificate get a deeper rescue pass (`r542.py`: (4, 3), (6, 3), (4, 4), (8, 3)), a TF test of the arguments and a
capped BFS of τ' p⃗.

| N | items (terms × 8 sides) | certified | first pass K = 1 / 2, rescue K = 3 | argument builds τ_s itself (TF fails) | open | violation |
|---|---|---|---|---|---|---|
| 2 | 8 | 8 | 8 / 0, 0 | 0 | 0 | 0 |
| 3 | 16 | 16 | 14 / 0, 2 | 0 | 0 | 0 |
| 4 | 40 | 40 | 36 / 2, 2 | 0 | 0 | 0 |
| 5 | 112 | 112 | 103 / 5, 4 | 0 | 0 | 0 |
| 6 | 336 | 336 | 315 / 9, 12 | 0 | 0 | 0 |
| 7 | 1,056 | 1,054 | 997 / 24, 33 | 0 | 2 | 0 |
| 8 | 3,432 | 3,425 | 3,258 / 71, 96 | 0 | 7 | 0 |
| 9 | 11,440 | 11,424 | 10,927 / 196, 301 | 1 | 15 | 0 |
| **2–9** | **16,440** | **16,415** | 15,658 / 307, 450 | **1** | **24** | **0** |
| 10 (partial, biased) | 12,136 of 38,896 | 12,130 | 12,130 / 0, — | 6 | (not run to the end) | 0 |

(`ftab.py` on `lefford_out/f2–f9.jsonl` + `rescue.jsonl`; `ftab_RF.txt`.) Certificates: up to 280,708 transitions (K = 3).
The **TF failures** are arguments that are τ_s itself or reduce to it (`y τ¹` at P1 and P2; at N = 10 five more P1
arguments reducing to τ¹): C78 does not apply to them. **Vacuity**: 16,410 of the 16,415 certificates give τ_s no
run state at all; the other 5 (P2 side 1, arguments `S (S (S S) S)`-like, where A_s = B_s = `S (S S) S`) give τ_s a
run state never in argument position (non-vacuous at the automaton level; BFS finds no actual occurrence).

**The 24 open items** are all at **P2** (16 at side 1, 8 at side 2) and all of the shape `y S q w⃗`: first argument
`S`, second argument q = `S X S` with X ∈ {`S S`, `S S S`, `S (S S)`, `S (S (S S))`} (22 items) or q ∈
{`S S (S (S S) S)`, `S S (S (S S)) S`} (2 items), and a tail w⃗ of one to three arguments `S` / `S S` / `S S S` (e.g.
`y S (S (S S) S) S`, `y S (S (S S S) S) S S`). The `S X S` shape is the one the T family puts into its sides
(T(X) = `S (S (S S) S) (S X S)` / …; P2 = T(S S)), so these are the arguments closest to the filler's own structure.
On them: no certificate in the first pass, the K = 3 rescue ((4,3), (6,3), (4,4), (8,3), 60 s, 400,000 transitions),
the second rescue ((5,3), (3,3), (7,3), (5,4), 100 s, 600,000 transitions) nor a third rescue under six Python hash seeds ((5,3), (6,3), 60 s, 600,000 transitions;
144 runs, 0 certificates; `lefford_out/r3/`, `rescue3.jsonl`), nor further seeds 11–13 and 21–25 on
`y S (S (S S) S) S` / P2 side 1 locally (`hard3.txt`); TF holds for their arguments
(BFS, 5,000 terms); **bounded check** [measured, capped]: BFS of all one-step reducts of τ' p⃗ (≤ 150 leaves) explored
219,156–309,152 terms per item (cap 100,000 reached mid-level; `openbfs_a.jsonl`, `openbfs_b.jsonl`) and, on 11 of them
with caps 300,000–600,000, 710,562–1,040,602 on 10 (`openbfs_big.jsonl`) and 308,109 on `y S (S (S (S S)) S) S S` at
P2 side 2 (`openbfs_c.jsonl`); the reviewer's own BFS reproduces 229,079 / 308,109 terms (depth 17) on the two items it
reran: **τ_s never occurs, applied or not**. One of
them, `y S (S (S S) S) S` at P2 side 1, did get a certificate once, at (L, K) = (5, 3) with 115,826 transitions, accepted
by `check542.py` (`hard1.txt`, a run with a random hash seed); 16 later runs of the same strategy (R2, R3's six seeds, seeds 11–13 and 21–25) did not close
it, and the automaton was not saved, so it is counted as open.

### 5.4b Designed arguments built from the pieces of τ_s [checked in Python, 2 checkers]; the choice of arguments is a design heuristic

`pieces542.py`: per side, the pieces {S, A_s, B_s, S A_s, S B_s} ∪ {X, Y, S X : S X Y ∈ Pre\*(τ_s)} (5–12 pieces); the
arguments are a piece, a piece applied to a piece, or `S a b` with pieces a, b (k = 1), and every pair of pieces
(k = 2). As a **design heuristic, not a reduction**, these are the arguments a counterexample to C78 would plausibly be
made of (§5.5): they carry the halves of the Π(τ_s)-redexes literally.

| side set | items | certified (C78 holds) | argument builds τ_s itself (TF fails; C78 does not apply) | open | violation |
|---|---|---|---|---|---|
| k = 1 (pieces, applications, `S a b`) | 972 | **934** | 38 | 0 | 0 |
| k = 2 (pairs of pieces) | 458 | **458** | 0 | 0 | 0 |
| **all eight sides** | **1,430** | **1,392** | 38 | **0** | **0** |

Per side 30–520 items (P2 side 1 has the fewest pieces). Strategies: (12, 1) closes 1,388, (4, 3) 2, (6, 1) 1, (16, 1) 1;
up to 18,485 transitions. The 38 TF failures are arguments such as `S X Y` itself or `S (S X) Y`-shaped applications
that reduce to τ_s on their own. **One** certificate (P2 side 1, arguments `S`, `S (S S) S`) gives τ_s a run state
(τ_s is accepted by some state, never in argument position): non-vacuous at the automaton level, but a BFS of 23,936
reducts of τ' S (S (S S) S) finds no occurrence of τ_s at all [measured, capped]. Semantic control (`ctl4.py`; the
only artefact, `ctl4.out`, records 200 random certified items regenerated, BFS ≤ 600 reducts each, 55,827 reducts;
`ctl4.py` was edited after that run): the root is a run state of every reduct, τ_s never unapplied. **So in these tests,
even arguments that literally carry `S A_s`, B_s, `S X`, Y never make τ' build τ_s.**

### 5.5 What C78 needs, and C78's status

* **Vacuity is systematic.** In 16,410 of the 16,415 run-F certificates, in all 6,240 uniform ones and in 1,391 of the
  1,392 piece certificates τ_s has no run at all (the 6 others give it a run state, never an argument, and BFS finds
  no actual occurrence): on these arguments, τ' p⃗ never
  produces τ_s, not even applied. The certificates do not exhibit the mechanism a proof would have to control
  ("τ_s present, but only applied"); they show that for small arguments τ' never gets near τ_s. A proof of C78 for
  value-4 arguments must say why S-reduction of τ' p⃗ cannot assemble the literal redex `S a (S X) Y` with
  `S X Y ∈ Pre*(τ_s)` (Lemma B) out of A, B and the p's — e.g. by a finite typing of the pieces `S X`, `Y` (a regular
  invariant on which literal terms can sit in the second and third argument of a 3-argument S-spine), uniform in p.
* **Candidate counterexamples** have to be big or sit in the P2 residue: every pure-argument y-headed term with ≤ 9
  leaves is certified except the 24 P2 items of §5.4, and the abstract classes cover V₀. The design that would refute C78 is an argument p that receives (through τ''s reduction) a literal
  B_s next to a literal `S A_s` (`S z (S A_s) B_s` is the negative control). In the generic graphs of τ' z (z inert;
  `gen1.py`, `gen2.py`) z receives at most 3 arguments in head position, and **no term of any of the eight graphs
  contains `S A_s` or any `S X` with `S X Y ∈ Pre*(τ_s)`**, while the third component does occur (B_s, or some Y, is a
  subterm of the filler's material at P1–P3 side 1) [checked in Python, exhaustive: the graphs are finite, 27–846
  terms]. So the `S X` half of a Π(τ_s)-redex **cannot come from τ' alone** (with inert arguments τ' never builds it).
  *Inferred, not shown*: with real p, p interacts with A and B, so `S X` could be assembled from pieces of both. As a
  heuristic, a counterexample needs p to *carry* or help build `S X` and get it placed as the second argument of a
  3-argument S-spine whose third argument is Y, without p ever doing so alone. The designed piece search (§5.4b) tries
  exactly this.
* **Status.** C78 [conjecture]: proved for the V₀ classes (k ≤ 4) and for all pure-argument y-headed terms ≤ 9
  leaves except 24 P2 items [checked in Python, 2 checkers]; no counterexample; τ_s never even occurs in the bounded
  searches on the 24. C78^len: no separate evidence (the certificates prove the
  length-free form; on certified items the length condition is vacuous since τ_s never occurs); and after review M1,
  C78^len is not known to imply C77 either.

---

## 6. Ranked next stages

Ranked by (expected progress on the bottleneck set) × (certainty).

1. **TT census (compute, medium certainty, high value).** Enumerate irreducible arity-1 free-atom twin pairs as far as
   R54's census machinery reaches (17–20 leaves, `S`, `S u`, one-sided `S S b` sides included), and test each pair for
   the TT facts (shape S A B with A ≠ S, MV4, non-nesting, (i), (ii)). Inside T / U / V the facts hold to |X| ≤ 12
   (§3.3), so the census must look for primitive pairs outside the families. A pair failing TT would show where every per-pair
   lemma of Stages 531–541 stops; a clean census makes TT the natural next kernel target (MV4 from the shape is one
   `decide` over the M table).
2. **Kernel: the V₀ ideal and the uniform C78 certificates (small).** `{4, 7}` ideal as one `decide +kernel` over
   `CertAut.M`; a uniform one-sided soundness lemma (abstract leaf states with the M sub-automaton: every pure term of
   value v runs into the leaf) — a small extension of `TwinPStar.not_joinable_of_oneOK`'s soundness; pin a few of the
   6,240 certificates. Proposition R's converse first needs a repaired measure (review M1, §5.2 *Gap*: holes taken
   at the ancestor of their y-node, or C78^len with Lemma T's unshared measure); only then a length-indexed `Proj` / L₀
   in Lean (medium).
3. **C73^{2NTF} (compute + kernel, medium).** A uniform PP family for the C74 context family and its wrappers; and a
   generated census of 2NTF contexts (R74's records to N = 13 contain none, §3.2; 2NTF needs contexts that carry or
   build both sides, so generate them from the sides: wrappers of `S (S (S τ¹) (S τ²)) y`, `S τ¹ τ² y` and contexts
   with both sides as arguments), with PP on each. If 2NTF contexts are all literal-twin wrappers, C73^{2NTF} may be
   provable by one parametric automaton.
4. **C78 for value-4 arguments (paper + compute).** First the 24 P2 items of §5.4 (a different abstraction, e.g.
   the M-labelled / Pre\*-protected modes of `fc` / `tac`, or fixed hash seeds and longer budgets). Find the regular invariant behind the vacuity: track, for every 3-argument
   S-spine in reducts of τ' p⃗, whether its second argument can be literally `S X` with `S X Y ∈ Pre*(τ_s)`; the abstract
   leaves of §5.3 plus Pre\*-protected exact states are the natural carrier. Extend §5.4 to N = 10–11 with the K = 3
   strategies in the first pass (every item the first pass left open closed at K = 3 or not at all).
5. **MH^A (paper sketch → paper).** Write heterogeneous Lemma P\* (multi-substitution Lemma L over δM) and Theorem A\*;
   identify the shared-side case (τ¹ᵢ = τ²ⱼ) and whether C44′ can be strengthened to exclude it.
6. (Low) The 8 no-completion instances; Proposition T; C44′ (no idea; nothing to schedule).

**Not recommended:** more one-sided certificate pins of vacuous kind; further C76 hunts with capped BFS (every R_y search
on an H-rejected y-active context is capped, R74 §1.4 — they cannot find what they look for).

**Honest assessment.** The one-hole layer is now in good shape: two kernel-sound routes, one of them (A\*) reducing the
remaining open content, C77, implies a pure-S statement about twin sides applied to pure material (C78), which is
clean, plausible and certifiable per instance when a certificate is found; whether C78 also suffices is open (§5.2
*Gap*). But the whole twin layer is conditional on two classification statements — C44′ (deep
equality is twin-generated) and TT (twin sides have the shapes the lemmas need) — and neither has a proof idea. A
decision of RTA #97 is not in sight; a theorem "RTA #97 is decidable iff C44′, given TT, C77, C73^{2NTF} and MH" is the
realistic target of this line. **RTA #97 open.**

---

## 7. Files, compute log, kernel names

**Code and artefacts** (`probes/prototypes/stage542/`, untracked):
* `gen1.py` — generic graphs of τ' z, z-headed spines (§5.5); `mv.py` — the pure M table, the {4, 7} ideal, side values;
  `cls.py` — counts of pure terms by M value (§5.3), S-law check on pure values (0 failures).
* `ucert.py` — completion with abstract M-leaves and concrete leaves; `check542.py` — independent checker; `ctl542.py`,
  `ctl2.py` — negative and semantic controls; `uspecs.txt`, `uni.jsonl`, `uni.log`, `uni_check.txt` (k ≤ 3) and `uspecs4.txt`, `uni4.jsonl`,
  `uni4.log`, `uni4_check.txt` (k = 4) — the 6,240 uniform certificates (automata saved in full).
* `gen2.py` — Π-pieces in the generic graphs (§5.5); `ntf2.py` — 2NTF count over R74's hunt records (§3.2);
  `tt_T.py`, `tt_T8.txt`, `tt_UV8.txt`, `tt_TUV9.txt`, `tt_TUV11.txt`, `tt_TUV12.txt`, `tt_TUV12b.txt` — TT facts on
  T / U / V (§3.3).
* `w542.py` — run F (pure-argument y-headed terms, per-instance certificates; its docstring lists stale strategies
  (6,1), (8,1), (6,2), 20 s — the code and §5.4 use (12,1), (6,1), (16,1), (8,2), 15 s; automata not saved; the completion's
  outcome depends on Python's set-iteration order, i.e. on `PYTHONHASHSEED`, so a regeneration with the recorded
  (L, K) gives *a* certificate on easy items but may fail to close on hard ones — the third rescue saves any automaton it finds,
  `lefford_out/r3/cert_*.json`; it found none); `r542.py`, `r542p.py` — rescue passes (local / pooled); `ftab.py` — the
  §5.4 table; `ctl3.py` (+ `ctl3*.out`) — semantic control of run F and rescue certificates; `openbfs.py`,
  `openbfs_a.jsonl`, `openbfs_b.jsonl`, `openbfs_c.jsonl`, `openbfs_big.jsonl`, `hard1.txt`, `hard3.txt` — bounded checks
  and strategy probes on the open items; `r542one.py`, `r3sum.py`, `rescue3.jsonl` — the hash-seed rescue;
  `open27.jsonl`, `open28.jsonl`, `rescue27.jsonl`, `rescue28.jsonl`, `rescue28.log` — the stopped local rescues;
  `open3.jsonl`, `open4.jsonl`, `open_rest.jsonl`, `two.jsonl` — item lists;
  `smoke542.py`, `smoke6.txt`; `lefford_out/` — run F / R / R2 outputs, launch scripts and logs; `lefford_timeline.txt`.
* `pieces542.py`, `pieces.jsonl`, `pieces.log`, `ctl4.py`, `ctl4.out` — §5.4b; `ctl5.py`, `ctl5.out` — §5.3 (iv).
* `hunt542.cpp` — a copy of Stage 540's `hunt540.cpp` with two extra modes (`pure`, `sidefile`); built and smoke-tested
  only (every R_y search on pure-argument terms capped already at N = 7, so the capped BFS hunt was dropped in favour
  of certificates); `smoke7.jsonl` (115 terms, N = 7, all R_y searches capped); `t1.jsonl`, `t2.jsonl` — first
  engine smoke tests.

**Compute log.** Laptop: every job under `memguard.sh` (3–12 GB) and `timeout`, `PYTHONDONTWRITEBYTECODE=1`, one heavy
job at a time (one slip: a 6-leaf smoke test of `w542.py` was started without memguard and stopped after < 2 min).
Jobs: `gen1.py`, `gen2.py`, `mv.py`, `cls.py` (seconds); `hunt542` smoke at N = 7 (stopped by its 300 s timeout,
115 / 132 terms, all R_y searches capped); the uniform certificates k ≤ 3 (≈ 1 min) and k = 4 (≈ 2 min) with
`check542.py`; controls `ctl542.py`, `ctl2.py`, `ctl3.py` (run F: 150 + 300 + 400 + 600 + 1,000 + 600 sampled items, rescue: 60 + 150,
regenerated, ≈ 3.4 M reducts in all, 0 root-missing reducts, τ_s never unapplied; overlapping samples), `ctl4.py`, `ctl5.py`; `pieces542.py`
(≈ 4 min); `tt_T.py` (T / U / V to |X| = 12); `ntf2.py` over R74's hunt records; two local rescue passes (`r542.py`,
superseded by the lefford rescue and stopped).
Lefford (`~/ccp/s542`, python3.11, numpy stub, `from poolguard import Pool`, `maxtasksperchild` 300): run F
(`run.sh`: `w542.py` N = 2 … 9, then stopped before N = 10), run F2 (`run2.sh`: N = 10, stopped after about a minute;
the 12,136 finished items are kept as a biased partial, `lefford_out/f10_partial.jsonl`), run R (`run3.sh`: pooled
rescue `r542p.py`), run R2 (`run4.sh`: second rescue of the 24 items left, deeper strategies; 24 workers × 2.9 GB +
3 processes = 78 GB), run R3 (`run5.sh`: 24 items × 6 hash seeds, `r542one.py` via `xargs -P 24`; **process slip**:
each task is a `timeout 200` wrapper plus its python, both under the 2.9 GB `ulimit`, so the nominal cap sum was
148 GB > 80 GB (wrappers ≈ 1 MB each, real worst case < 72 GB); not stopped, because the task PIDs were not recorded
and may not be killed from a process listing — the lesson of R74 m4 ("record PIDs of children too") recurred;
`run5.sh`'s header still claims "27 × 2.9 = 78 GB"; bounded by the 200 s / 2,400 s timeouts). Each of F, F2, R: 22 workers + pool parent + `timeout` + launching shell, `ulimit -v 3 GB` on every process
(25 × 3 = 75 GB ≤ 80 GB); never two runs at once was intended, but **is not evidenced for F → F2**: the timeline
records run F's N = 9 pool continuing at 20:50:56, F2 (75 GB nominal) launched at 21:02:58 with no N = 9 end time, and
the local `f9.jsonl` copy is stamped 21:03:03, so two ~72–75 GB runs may have overlapped. Launched with `ssh -n` and
`setsid nohup … &`; PIDs written to `out/*.pid` and killed only by those PIDs (`lefford_timeline.txt`), but the
`out/*.pid` and `*.done` files were **not copied back** to `lefford_out/`, so the PID discipline cannot be audited from
the artefacts. Slip: the first launching ssh stayed attached (the remote command continued after the background `&`),
the 4th stage in a row (R72, R73, R74 m4); it was stopped locally, the remote run unaffected; later launches used a
subshell. Slip: `probes/prototypes/stage540/__pycache__/lib540.cpython-312.pyc` was written during this stage (a
`PYTHONDONTWRITEBYTECODE` slip while importing `lib540`); untracked, deleted file by file before the review commit. Outputs copied to `lefford_out/`; `~/ccp/s542` deleted at the end (§7, cleanliness).

**Kernel names cited, grep-checked** in `CombinatorCalculusPlayground/` (file of definition; the reviewer grep-checked
all of them again and read the statement of every theorem the §2 graph leans on): `conv_iff_joinable`
(Reachability), `stepsDecidable` (Decidability), `AddressAC.decidable_of_AC`, `C45.{certified_iff_Hacc,
joinable_of_Hacc}`, `TwinEQ.{FreeTwin, twinPair, ss_R56reducible, st_eq}`, `AddressAC.{address_lift, AddrWitness.not_joinable}`, `TwinRoute.certOK_sound`, `TwinOmega.joinable_iff_Hacc_on_nfTwin1`,
`TwinFinalHit.not_joinable_of_inPStarA_FH`, `TwinInvCerts.c61_false`, `TwinInvSep.sep_of_elim_defer`,
`TwinObstr.no_elimSep_of_obstrOK`, `TwinRouteH.{not_joinable_multi, not_joinable_of_certOKH}`, `TwinMH.mh_headhole_sep`,
`TwinMHTheta.theta_family_sep`, `TwinElim.lemmaE`, `TwinPP.{lemmaL, lemmaJ, not_joinable_of_pairOK,
no_pairOKF_of_pure}`, `TwinPPA.{macc_of_pure, M_row1_row4, mv_sides, not_joinable_of_fix, not_joinable_of_tab}`,
`TwinPStar.{lemmaPStar, lemmaPStar_sides, theoremAStar, theoremAStar₂, pside_all, c74_P1234, not_joinable_of_oneOK}`,
`TwinLemmaB.{lemmaB, lemmaB_term, h1_iff_pi, lemmaL0, corB1, corB1_nest, uocc_sub_iff, propFStar, tf_of_h1, tf_iff_pi, nn_P1,
pre_finite, preStar_shape}`, `TwinPropN.{propN, tf_iff_hy, corN1, corN1_P1, corN2_P1, notJoin_of_N, notJoin_rs, c75_rs_P1,
rs_rejected, nb_rs, lemmaT, propL, propL_sides, condsOK_pairs, propFStar_L}`.

---

## 8. Review corrections (Stage 542)

Adversarial review: **0 blocking, 1 major, 3 minor, 11 nits.** All applied by editing; no new compute beyond the
reviewer's. Verdict: the synthesis is sound in its kernel citations, the {4, 7} ideal and the certificates are right
and reproducible; the major finding is that Proposition R's main direction (C78^len ⇒ C77) is not proved. The
reviewer's independent confirmation:

* **The dependency graph.** Every kernel name of §7 and §1–§4 exists; every [kernel] arrow of §2.2 matches its Lean
  statement and hypotheses (read for `TwinPP.not_joinable_of_pairOK` — no MV4 and no H-rejection, any number of
  holes; `TwinPStar.theoremAStar(₂)` / `lemmaPStar` — MV4 on the H side only, `toCtx` homogeneous; `TwinPropN.corN1` /
  `notJoin_of_N`; `TwinLemmaB.tf_of_h1`, `corB1_nest`, `propFStar`, `h1_iff_pi`, `pre_finite`, `preStar_shape`,
  `condsOK_pairs`, `lemmaL0`). No arrow is weaker than drawn except Proposition R. "A\* replaces C73 on TF₁ ∨ TF₂" and
  "2NTF needs C73" are exact; no circularity.
* **MV4 from the shape and the {4, 7} ideal** recomputed from the Lean `mrows` (`mtab.py`, `ideal.py`): pure values
  {0, 2, 4, 6, 7, 9, 10, 11}, no application has value 0, **M(S A B) = 4 for every pure A ≠ S**; {4, 7} an upward
  ideal on pure values; the S-law on all 40³ triples, 0 failures; 377 of 2,674,440 at 15 leaves.
* **Certificates.** The reviewer's own checker (`myu.py`) accepts **all 6,240 uniform certificates** (τ_s has no run
  state in any; `mleaf` covers {2, 6, 9, 10, 11}); semantic control, 920 items / 1,324,432 reducts, 0 violations.
  **440 / 440** run-F and rescue certificates regenerated under other `PYTHONHASHSEED`s pass the same checker; the 5
  non-vacuous P2 items regenerate and pass.
* **The 16,440 run-F census reproduced exactly** from the raw files (16,415 cert / 24 open / 1 TF fail; f10 partial
  12,130 cert, 6 TF fails); the open-item BFS numbers (229,079 and 308,109 terms, depth 17) reproduced; the §5.4b piece
  counts exact.
* **TT spot-checks** (own Pre\*): 360 random X with |X| = 10–12, 0 failures; the hardest cap-limited instance finite
  and `S X Y`-shaped; constructors match `TwinFamilies.lean`; instance counts 23,714 / 58,786 right.
* **The 2NTF count exact**: 4,035,028 (context, pair) items, 1,551 one-sided, 0 both.
* **The 8 no-completion instances**: inert BFS (cap 100,000) and H BFS (cap 30,000) find no violation on either side —
  twin-free on both sides as far as capped searches see, so unresolved in both routes.
* **Process**: all five launchers capped at the top; `~/ccp/s542` absent and no Stage 542 process on lefford or the
  laptop; no tracked file modified.

The reviewer's scripts and outputs are kept untracked in `probes/prototypes/stage542/review_r75/` (`r75rev/`:
`mtab.py`, `sides.py`, `ideal.py`, `myu.py`, `regen.py`, `sem.py`, `openmy.py`, `tt_spot.py`, `tt_spot_lib.py`,
`tt_hard.py`, `nc8tf.py`, `nonvac.py`).

| finding | fix |
|---|---|
| M1 Proposition R's length bookkeeping "L_i ≤ L" is false: Lemma T's case 3 duplicates holes (`proj_step`'s `S` case uses `hc` twice), so a step before the duplication is counted once per copy; concrete instance at P1 side 1, t = `y (S S S (y S))`, L = 4 vs hole reduction 5; so C78^len ⇒ C77 is not proved | Proposition R downgraded: C77 ⇒ C78 [paper, R75, reviewed once]; the converse [paper sketch, R75, gap] with a *Gap* paragraph (mechanism, the counterexample, two possible repairs) and *What survives*; "C77's open core is exactly the pure-argument case" withdrawn; "C78^len via Proposition R" dropped from the title, §0 (Task 2 (a), the second sufficient set), §2.1 (C78 row), §2.2 (arrow now marked "NOT proved; on no route"), §3.5 (C77 stays the member; C78 a necessary consequence and a pure-S target, not a proven replacement); new ⚠ bullet in §4; Weak points name the gap; §5.5 status; §6 next stage 2 (repair the measure first); honest assessment |
| m1 bottleneck justification: "the one-hole items are per-instance decidable" is false (TF_s / H_s only semi-decided by certificates whose completeness is open; the 8 no-completion instances have no certificate in either route and are twin-free on both sides as far as capped searches see); "PP works on every context tested" contradicts §2.3; the §3.6 table does not single out TT over C77 / MH^A | §0: "per-instance certifiable when a certificate is found (no completeness)", violations r.e., only the per-pair hypotheses decidable; the 8 instances named as the unresolved residual of both routes (with the reviewer's capped searches); Route PP restated with its actual evidence (13 C74 contexts; 74,354 / 76,096 and 17,196 / 18,000, remainder time-capped); bottleneck restated in §0 and §3.5: C44′ stands apart, TT, C77, MH^A, C73^{2NTF} co-equal behind it (TT differs in kind, not likelihood); §2.3 row for the 8 instances |
| m2 Task 2 wording: §5.3 title "outside {4, 7}" includes value 0 (S), whose mixed tuples are an uncovered infinite class; §5.5 "the `S X` half must come from the arguments" inferred from inert-argument graphs only; §5.4b "the arguments a counterexample would be made of" a heuristic | §5.3 title "{2, 6, 9, 10, 11} (value 0, the term S, excluded)", and a "Not covered" sentence (tuples mixing S with V₀, e.g. τ' S p with M(p) = 9); §5.5 "cannot come from τ' alone", labelled inferred, with p ↔ A, B interaction named, the rest "as a heuristic"; §5.4b "design heuristic, not a reduction" (also in the heading) |
| m3 process: run R3 nominal cap sum 148 GB > 80 GB and task PIDs unrecorded (repeat of R74 m4), `run5.sh` header still says 78 GB; attached first launching ssh (4th stage in a row); one laptop smoke test without memguard; F N = 9 pool completion before F2 launch not evidenced (`f9.jsonl` copied 5 s after F2's launch); `out/*.pid` / `*.done` not copied back; `stage540/__pycache__/lib540.cpython-312.pyc` written during this stage | §7 compute log: the R74 m4 recurrence and the stale `run5.sh` header added to the R3 slip; "never two runs at once" now "intended, not evidenced for F → F2" with the timestamps; `.pid` / `.done` not copied back; attached ssh named as the 4th stage in a row; the `__pycache__` slip recorded (untracked; deleted file by file before this commit); the memguard-less smoke test was already disclosed |
| nit a `ctl4`: report said 300 items / 85,522 reducts; the only artefact `ctl4.out` says 200 / 55,827, and `ctl4.py` was edited afterwards | §5.4b quotes the artefact (200 items, 55,827 reducts) and notes the later edit |
| nit b "710,562–1,040,602 on 11 of them": one of the 11 explored 308,109 | §5.4: range for 10, 308,109 for `y S (S (S (S S)) S) S S` at P2 side 2; reviewer's reproduction recorded |
| nit c §2.2 non-nesting for T / U / V "bounded to 11 leaves of X, R70" stale | §2.2: X up to 12 leaves (R70 to 11, this stage to 12) |
| nit d rows 6, 7, 11 constantly 4 only on pure columns | §3.3: "on pure values (not on all 40 columns)" |
| nit e largest proper subterms of τ¹ / τ² in the wrong order | §3.3: max(5, n + 2) in τ¹, n + 5 in τ² (n the leaf count of X) |
| nit f "C78^len ⇒ C78 (take the shortest violation)": the root case is outside C78^len and is excluded by (ii) | §5.2: root case excluded by (ii) (τ' p⃗ has an S-spine with ≥ 3 arguments, Pre\*(τ_s) ⊆ `S X Y`); "shortest" dropped |
| nit g `w542.py` docstring lists stale strategies | §7: the stale docstring noted next to the strategies actually used (the file is untracked prototype code; left as is) |
| nit h "2NTF is rare" unsupported (known 2NTF family starts at ≥ 24 leaves) | §3.2: "none found at ≤ 13 leaves", the exact capped count 4,035,028 / 1,551 one-sided / 0 both, and the ≥ 24-leaf remark; §0 the same count |
| nit i `ss_R56reducible` is for `NfTwin1`, not `FreeTwin` in general | §3.3 reworded |
| nit j poolguard's SIGTERM handler crashes (`RuntimeError: reentrant call inside <stderr>`, a `print` in the handler; `f10.err`) — a bug in the tracked `probes/poolguard.py` | Recorded here for a ticket; not fixed in this docs-only stage (harmless here: 0 processes left) |
| nit k §2.2 "MH (homogeneous) ⇐ C76": the multi-hole use needs C76 in multi-hole form; C77 supplies it via `corB1_nest` | §2.2: "C76 (multi-hole form) / C77", with the `corB1_nest` note |

Status after review: no joinable pair. **Synthesis graph** [as labelled, reviewed once]: every kernel arrow as
drawn. **Proposition R**: C77 ⇒ C78 [paper, R75, reviewed once]; the converse C78^len ⇒ C77 [paper sketch, R75, gap:
Lemma T case 3 duplicates holes]. **The {4, 7}-ideal class**: C78 for every argument tuple (k ≤ 4) with M values in
{2, 6, 9, 10, 11} [checked in Python, 2 checkers + reviewer]; per-instance C78 for every pure-argument y-headed term
≤ 9 leaves except 24 P2 items [checked in Python, 2 checkers; 440 / 440 regenerated certificates pass the reviewer's
checker]. **C78, C79 (TT)** [conjecture]. Bottleneck: C44′ apart; TT, C77, MH^A, C73^{2NTF} co-equal. C73, C76, C77
open in general; the 8 no-completion instances unresolved in both routes. **RTA #97 open.**
