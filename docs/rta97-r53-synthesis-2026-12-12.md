# R53: the decidability architecture for RTA #97. What is proved, what remains, what to attack next (Stage 502, synthesis)

**Scope.** Docs only. This report reads STATUS.md, `docs/rta97-notes.md` §§39–94 (closely from §55), the
R41–R52 recon reports (their review-corrected versions) and the kernel files under `CombinatorCalculusPlayground/Universality/`.
I grep-checked every theorem name cited here against the source and `Audit.lean`. I ran one light computation (§3.5, on
the laptop, peak about 1.05 GB (reviewer rerun under memguard), about 3 minutes; the 14-leaf run took about 150 s). Nothing was run on lefford.

**Labels.**
* [kernel]: a named Lean theorem, axioms ⊆ {propext, Quot.sound}.
* [kernel schema]: the lemma is in the kernel; the instances are computed in Python.
* [paper, reviewed]: argued in a recon report and adversarially reviewed.
* [paper, R53]: argued here for the first time and not reviewed. Treat these with care.
* [measured]: a count.
* [checked in Python]: a computation, not a proof.
* conjecture.
* heuristic: a reading, not a claim.

---

## 0. Verdict in one paragraph

The project's working decision procedure is a dovetail. One side enumerates joins. The other side enumerates
*non-joinability witnesses*, and every witness type in use is sound in the kernel. RTA #97 is decidable as soon as the
witness types are **complete**: every non-convertible pair has some witness. Here is the current architecture:
1. Signature-conflict pairs have a finite conflict path. This is a witness by kernel schema.
2. Every other non-convertible pair is assumed to be a twin substitution (C44).
3. A twin substitution joins iff its context is H-accepted. The "if" direction is [kernel]; the "only if" direction is
   C43-hard.
4. C43-hard is [kernel] on the regular stratum L(H) ∪ P ∪ P\*A. Outside it, for one-hole contexts, it reduces to
   bare-atom visibility C49 [paper, reviewed]; multi-hole contexts outside P_Z are MH.

**The minimal open set** is:
* C44 (made precise in §2.3);
* C49(σ) for the BEKW state σ of each primitive twin class (P1, P2: 24; P3: 23; P4: 25);
* a multi-hole reduction (MH, registered as C53);
* (EQ, registered as C52) every twin pair (τ₁, τ₂) satisfies st τ₁ = st τ₂ and rh τ₁ = rh τ₂, or a C49 variant for
  unequal classes [measured: all 10 pairs ≤ 14 leaves; open in general];
* Q10, unless C44 is stated to cover partial signatures.

All of these are implied by, and could be replaced by, one twin-free statement. I propose it as **AC, address
completeness** (registered as C51): every non-convertible pair of S-terms has an address witness (reducts that differ
observably at one SpineBottom address). AC ⇒ decidability is immediate (§1.4), but AC is a witness-completeness
conjecture of the same type as C33′, with a different witness family. It is an alternative minimal set, not a
reduction of the problem. The third alternative is C33′ alone (route R).

**Weakest links.**
* **C44 has no non-vacuous independent evidence.** The whole-slice censuses through 17 leaves contain *no* deep-equal
  non-convertible pair at all [measured; BEKW-state lemma kernel, s3 / base-signature separations hash-inferred,
  ≤ 16-leaf transfers from R43 / R44, §79(2); "deep-equal" means equal up to the depth b reached]. Every deep-equal
  pair ever examined was built from twins.
* The C49/C48 core is "all dynamics" (R52 §5), and its λI analogue is false [heuristic, by analogy; see §1.4].
* Narrowing C47 with stratum rules does not converge. The residual share of H-rejected P1 contexts grows with size:
  exact sizes give 21.96 % (≤ 11), 27.3 % (= 12: 53,108 / 194,444) and 30.75 % (= 13: 227,009 / 738,191). The
  13-leaf residual was not re-checked by the R52 review (§94 (5)).

**Recommendation.**
* Stop adding stratum rules.
* Next: a candidate search for C44 and AC, including a twin-blind generator and the spiral-shaped candidates of
  §3.1. Computation yields candidates, not refutations (§3.1); Stage 503 has stated decisive outcomes (§4.2).
* Then an adversarial and theoretical attack on the visibility core (C49/C48), using what the λI counterexample needs
  and S forbids (Waldmann's no-spiral theorem, C31).
* In parallel, a small kernel stage that makes the top link "AC ⇒ decidable" and the C49 ⇒ C47 transfer formal.

---

## 1. The decision-procedure architecture

### 1.1 The top link: decidability from witness completeness

**L0.** RTA #97 is decidable if every non-convertible pair `(t, u)` of S-terms has a witness from a recursively
enumerable, kernel-sound witness family W.
* Status: [paper, trivial] (§40(3)). Run join search and witness search in parallel. The join half halts iff `t ~ u`,
  by Church–Rosser (`conv_iff_joinable` [kernel], `Reachability.lean`; it has no `Audit.lean` pin of its own, its axioms are checked transitively through pinned consumers such as `pq_family_not_conv`).
* C33′ (regular separability on reducts) is the special case W = {TreeAut certificates on reducts}. It is **not**
  needed in general.

The witness types in use, all sound in the kernel:

| witness | soundness | file |
|---|---|---|
| TreeAut certificate on reducts | `TreeAut.not_joinable_of_cert` [kernel] | TreeAut |
| different BEKW state | `HnfAut.st_conv` [kernel] (35-state model, `modelCheck_ok`) | HnfAut |
| signature conflict path (outer items of state-34 prefixes, hnf arguments, arity, normal form, nestings) | `not_joinable_of_outer_st`, `_st₂`, `not_joinable_hnf_args`, `not_joinable_hnf_arity` [kernel schema] | HnfSep, Certificates |
| item-lift separator | `not_joinable_of_liftIn`, `not_joinable_of_bekw_lift` [kernel] for outer-item (A) paths only | ItemLift |
| rigid-prefix (NP) lift | `NPLift.np_lift`, `rigid_of_acc` [kernel] | NPLift |
| distinct normal subterms at a persistent SpineBottom address | `SpineBottom.not_joinable_of_extract` [kernel] (any K-free pair; twin form `exposed_not_joinable`) | SpineBottom |
| exposure of a filler class | `SpineHole.not_joinable_of_XE` [kernel] | SpineHole |
| family automata | `pq_family_not_joinable`, `famG/P/T/H/O/D/W_not_joinable`, `c30_family_not_joinable`, `np_family_not_joinable` [kernel] | PQFamily, C0Family(2), TowerFamily, NPLift |

### 1.2 The stratification of non-convertible pairs

```
RTA #97 decidable
  ⇐ [L0: paper, trivial; witness soundness kernel]
W-completeness: every non-convertible pair (t, u) has a witness
  ⇐ (S1) ∧ (S2) ∧ (S3), where the three strata cover all non-convertible pairs:

(S1) SIGNATURE-DIFFERENT pairs (a finite R33 conflict path exists)
     — the conflict path itself is a witness             [kernel schema; the "every path is a nested
                                                           instance of the HnfSep lemmas" claim is paper, R33 §2]
     — also a finite TreeAut separator (ItemLift)         [paper, reviewed (R41); kernel for A-only paths]
     — also a single-witness address form (§1.4)          [paper, R53]

(S2) Q10-PARTIAL pairs (the comparison hits a node that is not in BEKW state 34 and has no hnf)
     — EMPTY if Q10 holds                                  [conjecture Q10; 0 counterexamples in 13.4 M terms ≤ 16
                                                           leaves + 100 k random (§61)]
     — otherwise no route exists; fold into C44 (§2.3)

(S3) DEEP-EQUAL pairs (signature-equal at every depth, not convertible)
     ⇐ C44: (t, u) is convertible to a twin substitution C[τ₁] / C[τ₂]          [conjecture]
     ⇐ transfer: a witness for C[τ₁] / C[τ₂] gives one for (t, u)
        (common reducts + Lemma F `extract_persist` + confluence)                 [paper, R53; immediate]
     ⇐ (EQ): both twins lie in one class (σ, ρ)                                    [conjecture C52; measured ≤ 14 leaves]
     ⇐ for the twin substitution:
        (T1) H decides certifiability: Certified C ↔ Hacc C                        [kernel: C45.certified_iff_Hacc,
                                                                                     decCertified]
        (T2) H-accepted ⇒ joinable (any fillers joinable under application)        [kernel: C45.joinable_of_Hacc]
        (T3) H-rejected ⇒ a witness (exposure)  = C46 (per class; any number of holes; the XE forms need EQ)
             — on L(H)-complement ∩ (P ∪ P*A): exposure, so not joinable            [kernel: not_joinable_of_inP(M),
                                                                                     not_joinable_of_inPStarA,
                                                                                     joinable_iff_Hacc_on']
             — + R2s rule (□ x over a literal S u)                                  [lemma kernel (XE.s1); pA rule
                                                                                     not yet in the predicate]
             — residual one-hole (68,624 P1 rows ≤ 12; 227,009 at 13):
                 C47 ⇐ C49(σ) for σ = BEKW state of the twin class                  [paper, reviewed (R52 §2.2);
                                                                                     kernel target
                                                                                     exposed_of_atom_address not built]
                 C46 (one hole) ⇔ C47                                               [paper, reviewed (R50)]
             — multi-hole beyond P_Z: OPEN (MH = C53)                               [the Z-split fails on `Z S Y` for
                                                                                     P1, P2, P4 (R50)]
        (T0) twin-rule irrelevance: C42 ≡ C43 for P1–P4                            [kernel: ycertified_iff_certified;
                                                                                     any class with M(τ) = 4]
```

### 1.3 What each kernel piece buys

* **(S1) is closed as far as soundness goes.** Every conflict found is a witness, so S1 needs no conjecture. What is
  not formal: (a) one computable Lean `sig` with a soundness lemma, and (b) ItemLift for hnf-argument (B) levels and
  arity leaves (R41 is paper for those).
* **Inside (S3), the joinable side is finished.** It follows from (T1) + (T2) [kernel]. Certifiability is a 39-state
  regular language (minimal; 40 states with a sink), decidable in linear time.
* **The non-joinable side is finished on a regular stratum** (P ∪ P\*A), and on every one of the 97 known deep-equal
  pairs:
  * `deq97_not_joinable` [kernel] covers all 97 by explicit exposure.
  * 44 of them are also covered by Theorem P\*A alone (`deq97_PStarA_not_joinable` [kernel]).
  * The C₀ census families are also covered by family automata (`census50_not_joinable` [kernel]).
* **Twin-class genericity** [paper, R53, from the kernel statements]:
  * C45, Lemma L, Transfer, Theorem C, `exposed_not_joinable` and `joinable_of_Hacc` hold **for any two distinct
    normal K-free fillers**. The XE forms (`not_joinable_of_XE`, `not_joinable_of_inPStarA`, hence P\*A) need a common
    filler class (ρ = right-spine height, σ = BEKW state): `not_joinable_of_inPStarA` requires
    `st τ₁ = st τ₂ = σ` and `rh τ₁ = rh τ₂`.
  * `joinable_of_Hacc` needs only that `τ₁ v` and `τ₂ v` join for every v (one application, any argument), the
    kernel hypothesis `∀ v, Joinable (τ₁ v) (τ₂ v)`.
  * So, given (EQ), the twin class enters only through (i) arity 1, (ii) equal (ρ, σ), and (iii) the instance C49(σ).
    EQ is not a theorem: joinability of `τ₁ v` and `τ₂ v` gives `st (τ₁ v) = st (τ₂ v)`, not `st τ₁ = st τ₂`, because
    BEKW is not known to be extensional on A2, and nothing gives `rh τ₁ = rh τ₂`.
  * Every arity-1 twin is a normal `S a b`, so its σ lies in A2 = {d(d(0, x), y)} (22 states). That is exactly where
    R52's C49 ⇒ C47 argument applies.

### 1.4 A single twin-free statement that suffices: AC (registered in Stage 502 as C51)

**Address lift** [paper, R53; a five-line corollary of `extract_persist` plus confluence]. If K-free `t ⟶* t′`,
`u ⟶* u′`, `extract A t′ = some a`, `extract A u′ = some b` and `¬ Joinable a b`, then `¬ Joinable t u`. The three
forms below are instances of it, via `joinable_iff_nf_eq` / `not_joinable_of_extract` (i), `not_joinable_of_st_ne`
(ii) and `not_joinable_hnf_arity` (iii), all [kernel]. This is also the lemma the `decidable_of_AC` stage (§4.4)
should prove first.

**Address witness.** K-free reducts `t ⟶* t′`, `u ⟶* u′` and a SpineBottom address A (a token list over `node j`,
`s1`, `s2`, `sc`, `nf`, `na`) with `extract A t′ = some a`, `extract A u′ = some b`, where one of these holds:
* (i) a ≠ b and both are normal. This is `not_joinable_of_extract` [kernel].
* (ii) `st a ≠ st b`. Sound [paper, R53]: if `t ~ u`, a common reduct w of `t′` and `u′` has a single subterm x at A,
  and `extract_persist` gives `a ⟶* x` and `b ⟶* x`, so a and b are joinable and `st_conv` (with K-freeness from
  `extract_kfree`) gives `st a = st b`. BEKW state is not persistent at an address by itself; soundness comes from the
  joinability of the extracted subterms.
* (iii) a and b are hnfs of different arity. Sound by the same argument and `not_joinable_hnf_arity` [paper, R53].
  (iii) is not subsumed by (ii): the BEKW states with arity-1 / arity-2 behaviour overlap only in {8, 9, 10}
  (reviewer's computation from the BEKW table).

**AC (conjecture, proposed).** Every non-convertible pair of S-terms has an address witness.

**Consequences.**
* AC ⇒ RTA #97 decidable, by L0: address witnesses are r.e. and sound. This is immediate; AC is a witness-completeness
  conjecture of the same type as C33′, with a different witness family.
* AC is implied by the route of §1.2, by these steps [paper, R53]:
  * an R33 conflict path is an address witness: outer items are `nf^k na`, hnf arguments are `s1` / `s2` / `sc` after
    the head steps, and leaf tests are BEKW state, arity or normal form;
  * C44 + C46 exposures transfer to (t, u) through the common reducts (Lemma F), given EQ.
* So AC is weaker than the conjunction (C44 ∧ C46 for all classes ∧ EQ ∧ MH ∧ Q10) and stronger than decidability.
* AC does not mention twins, H, or signatures.
* AC is an S-analogue of a Böhm-tree completeness statement, with SpineBottom's bottom-up `node` tokens added. C30
  failed because INF is top-down only; the C30 pair is separated by `[node 3, s1, node 2]` (`c30_address` [kernel]).
* [heuristic, by analogy] The λI analogue of AC with the analogous token set fails on `G G w₁` / `G G w₂` (R52 §0.2:
  w is never an item; non-convertibility holds by w's fixed position in the head, which R52 does not argue; there is no
  SpineBottom token system for {I, B, C, S}). So, like C49, AC must use S-specific structure, and a refutation of AC
  would not by itself refute W-completeness for a richer witness family (e.g. NP / rigid-prefix witnesses).

**Why AC matters strategically.** It is the cleanest *target for a candidate search*, because a counterexample to AC is
exactly what would also break C44 + C46 (a census yields candidates only, see §3.1). It is also the cleanest *statement* for a kernel top link: "AC ⇒ Joinable is
decidable" is provable in Lean now, by `Nat.find` over a combined search once AC is phrased as a dichotomy.

---

## 2. Conjecture ledger (C30–C53 and the side conjectures)

Status key: **OPEN-core** = in the minimal set; **OPEN-side** = would give an alternative route; **aux** = supports a
core proof attempt but is not needed; **obsolete** = no longer on any route; refuted / proved as labelled.

### 2.1 Ledger

| id | current statement (short, exact where it matters) | status | evidence | serves |
|---|---|---|---|---|
| C30 | INF t = INF u ⇒ t ~ u | **REFUTED modulo the paper link ∀n InfAgree ⇒ INF equal** (`c30_counterexample` [kernel], §39) | — | dead route (INF + W3) |
| C31 | no S-term reduces to a term containing a convertible copy of itself as a proper subterm (convertibility-level no-spiral; literal case = BEKW Thm 14) | OPEN, **aux (revived, §3.1)** | H8: 223 M pairs, 0 joins, ≤ 11 leaves + ¼ of 12 [measured] | a necessary condition for AC / C49 counterexamples of spiral shape (heuristic) |
| C32 (twin form) | unapplied twin either certified or exposed as E0/E1/E2 on the INF | REFUTED modulo the same link (§39); C32-L1 a theorem; C32-deep superseded by C46 | — | lineage of C46 |
| C33 | every non-convertible pair is regularly separable (TreeAut) | OPEN-side | all certificates found | route R |
| C33′ | ... after reducts | OPEN-side; ⇒ decidability [paper] | all pairs ≤ 17 leaves decided (counts for C33′ only through R41's paper lift; B-levels not kernel); R42's 845 and the 97 deep-equal pairs separated | route R |
| C34 | every convertibility class regular | **REFUTED** `c34_refuted` [kernel] | — | — |
| C35 | regular class ⇒ rational INF | obsolete | — | INF line |
| C36 | DESC-G0 separates | superseded by C36-GF | — | — |
| C36-GF | `desc_gf_dovetail` halts `separated` on every non-convertible pair | OPEN-side (⇒ C33′) | no counterexample; as of §47, 33 y unseparated within budget (after Stages 454 / 461 / 462 the union reached 2,327 / 2,772, 9 y separated by neither lane) | route R |
| C37 | on twin contexts GF separates iff INFs differ | obsolete (INF line) | ≤ 7 leaves | — |
| C38 | `[i4.i2=34]`, `[i4.i4=34]` have no finite S-algebra | obsolete for C33′ (R41) | cap growth | — |
| C39 | bounded burial (competes with C38) | obsolete (R41) | — | — |
| C40 | R33 signature + replayed joins + Sig_GF0 decides conversion | OPEN-side (⇒ C33′) | every test pair; full ≤ 17 slice | route R |
| C40′ | dovetail lazy signature + joins + Sig_GF0h decides | OPEN-side | 0 budget on every test set (§79) | route R |
| C41 | no fixed finite M makes Sig_M + joins complete | OPEN (obstruction to "one M") | add-rate > 50 % (R42) | constrains route R only. Note: R46's per-class necessary condition (J_τ regular) now holds under C43, since J_τ = L(H) |
| C42 | C[τ₁] ~ C[τ₂] ⇔ C is R_Y-certified | **≡ C43 for P1–P4 [kernel]** (`ycertified_iff_certified`) | — | redundant |
| C43 | C[τ₁] ~ C[τ₂] ⇔ C is R₀-certified (any twin class) | easy ⇐ [kernel]; **hard ⇒ OPEN**, [kernel] on L(H) ∪ P ∪ P\*A | 0 contradictions on ≈ 398 k contexts + 1.8 M exhaustive exposure rows | (T3) |
| C44 | every non-convertible pair signature-equal at every depth is convertible to a twin substitution (multi-hole allowed) | **OPEN-core; weakest** | **vacuous** in whole slices (§3.1) | (S3) |
| C45 | H accepts ⇔ certified | **PROVED [kernel]** `certified_iff_Hacc` | — | (T1) |
| C46 | every H-rejected context (any number of holes) exposes a hole at a persistent address, per class | OPEN-core (one-hole ⇔ C47; multi-hole = MH) | all 220,951 census rows exposed | (T3) |
| C47 | every H-rejected one-hole context in the gap G exposes, per class P1–P4 | OPEN; ⇔ C46 one-hole; ⇐ C49 | 1.8 M exhaustive rows (P1 ≤ 13, P2–P4 ≤ 12) | (T3) |
| C48 | AV(K) for every pure one-hole K (σ = 34 block atom w; no H-hypothesis) | aux (only for rule V) | 209 M contexts ≤ 16, exhaustive [measured; the 12–16-leaf census not re-run by the review] | rule V; a sibling of C49 |
| C49(σ) | if every R₀-reduct of K[y] has an unapplied y, some R₀-reduct has `extract α D = y` | **OPEN-core** (σ = 24, 24, 23, 25 for P1–P4) | σ = 24: all ≤ 12 and 738,147 / 738,191 at 13 (44 not re-run; hv2 budget bug) [semi-decision hv2, routes symbolic, never replayed; the 12-leaf first pass had 2 misses resolved with more developments; not new coverage] | ⇒ C47 [paper, reviewed] |
| C51 (AC) | every non-convertible pair of S-terms has an address witness (§1.4: (i) distinct normal subterms, (ii) different BEKW state, (iii) hnfs of different arity, at one persistent SpineBottom address) | **OPEN-core alternative (twin-free); registered Stage 502** | 0 counterexamples known; evidence is the same populations as C44 (vacuous in whole slices); not tested | top link; ⇒ decidable |
| C52 (EQ) | every twin pair (τ₁, τ₂) has st τ₁ = st τ₂ and rh τ₁ = rh τ₂, or a C49 variant for unequal classes | OPEN-core (used by every XE form) | all 10 twin pairs ≤ 14 leaves [measured] | (T3) |
| C53 (MH) | multi-hole (incl. heterogeneous fillings) H-rejected contexts expose, outside P_Z | OPEN-core | R50: 4,000 contexts; Z-split fails on `Z S Y` | (T3) |
| C50 | no mute no-hnf S-term (some head reduct is P c⃗, m ≥ 1, st P = 34) | aux; possibly known (Waldmann) | all 251,409 BEKW-34 terms ≤ 14 [checked] | first step for a C48 proof; does not imply C48 |
| Q10 | every K-free term not in BEKW state 34 has an hnf | OPEN-core unless folded into C44 | 13.4 M ≤ 16 + 100 k random [measured] | (S2); R1/R2 rules |
| R29-UPS, PD-AP | engine-stream phase conjectures | obsolete for RTA #97 routes | — | — |

### 2.2 Redundancies and implications (all labelled)

* **C42 ≡ C43** for P1–P4, and for any class with M(τ) = 4 [kernel]. Drop C42 from any minimal set.
* **C46 (one hole) ⇔ C47** [paper, reviewed, R50]. **C49(σ_P) ⇒ C47(P)**. On R₀-witnesses and H-rejected contexts,
  C49(σ_P) ⇔ C47(P) [paper, reviewed, R52 §2.2]. So the one-hole content is **C49 alone**.
* **C46 ⇒ C43-hard per class** [kernel consequence: `exposed_not_joinable`].
* **C36 ⇒ C36-GF ⇒ C33′; C40 ⇒ C33′; C33 ⇒ C33′ ⇒ decidable** [paper]. These are route R and independent of route T.
  The R46 review found C43 and C33′ incomparable.
* **C44 ∧ C46(all occurring classes) ∧ C52 (EQ) ∧ C53 (MH) ∧ (Q10 ∨ C44 covers partial) ⇒ AC (C51) ⇒ decidable**
  [paper, R53]. AC ⇒ decidable is L0 and trivial; AC is a completeness conjecture, like C33′.
* **C48 and C49 are siblings, not one statement.**
  * C48: σ = 34, the atom is not an anchored leaf, and there is no H-hypothesis.
  * C49: σ ∈ A2, the atom is an anchored leaf, and the hypothesis is H-rejection.
  * Neither is known to imply the other. Only C49 is on the minimal route.
* **C50 does not give C48** (R52 §1.4).

### 2.3 Precision gaps in the current statements (paper, R53; to fix before testing)

1. **C44's "twin".**
   * R46 defines twins as distinct normal forms with `τᵢ v ⟶* N(v)`, i.e. arity 1. A primitive *arity-k* twin pair
     (k ≥ 2: `τ₁ v ≁ τ₂ v` but `τ₁ v w ~ τ₂ v w`) is outside C44 and outside H, which is "applied once".
   * Arity-k twins need not be `S a`: the census's one arity-2-strict pair, `S S (S (S τ₁))` / `S S (S (S τ₂))`
     (σ = 13 ∈ A2), is an `S a b`. It is, however, a P1 substitution in the context `S S (S (S □))`. The review extended
     the search to `S a` forms: all normal a ≤ 13 leaves, τ ≤ 14, bucketed by `nf (a w (v w))` (7 buckets: 5 are
     arity-1 twins, 2 are `a = S P1` and `a = S (S P1)`, P1 substitutions). It found only P1 / P2 / P4 substitutions.
     No primitive arity-2 twin of either shape exists among normalising applications with τ ≤ 14 leaves [checked in
     Python, reviewer, `r53rev/sa2.py`]. 1,621 of the `S a b` and 579 of the `S a` forms had a non-normalising
     application at arity 2 and are not covered.
   * Either C44 excludes arity-k twins (then C44 implicitly claims they never produce deep-equal pairs), or the route
     needs an H_k (an arity-k C45). See §3.5 for the census.
2. **C44's "twin substitution" with heterogeneous fillings.**
   * Multi-hole C44 should allow different twins (even different classes) at different holes, e.g. `C[τ₁, τ₂]` vs
     `C[τ₂, τ₁]`.
   * C46 and `inPM` are stated for uniform fillings.
   * A chain through `C[τ₂, τ₂]` does not give a witness for the endpoints.
   * MH must therefore cover heterogeneous fillings too.
3. **Partial signatures.** "Signature-equal at every depth" is undefined at a node outside state 34 with no hnf. State
   C44 over "no finite conflict path" (partial nodes compare equal). Then Q10 drops out of the minimal set.
4. **Equal filler class.** The XE / C49 ⇒ C47 argument uses one (ρ, σ) for both twins.
   * All 10 twin pairs found ≤ 14 leaves share (σ, ρ) (§3.5).
   * There is no theorem that twins share ρ or σ; this is the conjecture EQ (C52). A class with ρ₁ ≠ ρ₂ would need
     node tokens re-based per side.
   * Address witnesses (i) still work if the address avoids `node` tokens on the y-ended spine. C48's census routes
     never used `node` tokens.

### 2.4 The minimal open set

* **Route T (current line):**
  * C44 (with gaps 1–3 fixed);
  * C49(σ) for σ of each primitive twin class (P1, P2: 24; P3: 23; P4: 25; at most the 22 states of A2);
  * (EQ, C52) every twin pair (τ₁, τ₂) satisfies st τ₁ = st τ₂ and rh τ₁ = rh τ₂, or a C49 variant for unequal classes
    [measured: all 10 pairs ≤ 14 leaves; open in general]. Without EQ, σ and ρ are not class invariants and the C49 ⇒
    C47 argument is not applicable;
  * MH (C53; multi-hole, heterogeneous);
  * Q10 only if gap 3 is not fixed.
* **Single-statement alternative:** AC = C51 (§1.4). It is implied by route T and implies decidability.
* **Route R:** C33′ alone (or C40′ / C36-GF, each ⇒ C33′).

---

## 3. Weakest links, with candidate-search tests

### 3.1 C44: the least-supported statement on the route (highest priority)

**The evidence is vacuous.**
* R45: the full ≤ 17-leaf slice has **no** deep-equal non-convertible pair; the smallest known is C₀[P1] at 17 / 20
  (§79(2)).
* So "every deep-equal pair in the whole slice is a twin substitution" holds because there are none.
* Every deep-equal pair ever examined comes from a twin-generated population: the R42 slot census, the R43 12-leaf
  one-hole census, f47, R35, the tower families. R46 §1 already says the other populations "are not independent
  evidence".
* The 38 non-twin hard pairs ((P Q)ⁿ R / R′, R43's (t, u), the g8 group) are all signature-**different** at finite
  nesting (the family at b = 2n + 1, (t, u) at 7, the 28 8-class pairs by verified paths of their own depth, §77(2)).
  They show only that non-twin pairs can agree to unbounded *finite* depth across a family.

**Why it may fail** (heuristic, but concrete).
* Take an S-term E with `E x ⟶* P Q (E′ x)` and `E′ x ~ E x`, i.e. a C31-violating quasi-spiral with a parameter.
* Then E R vs E R′ unfolds to (P Q)^ω, with R buried at unbounded depth.
* Such a pair is deep-equal with no twin anywhere, and the parameter is never at a finite persistent address.
* It is exactly the λI phenomenon (`G G w →⁺ G G w S`). The literal spiral is excluded by BEKW Thm 14 (Waldmann).
* So **C31 is again a relevant necessary condition**: the simplest counterexample to C44 / AC / C49 has spiral shape
  at the convertibility level. Everything outside that shape must hide the parameter in an engine that grows without
  recurring, which is the C29 "halting self-reproducing head" regime.

**What a computation can and cannot produce.** C44, AC and C49 are ∀∃ statements and their hypotheses are not
decidable: "deep-equal" is an infinite-depth property measured only to b ≤ 7 or 16, and "not convertible to a twin
substitution" quantifies over the whole convertibility class. A census can therefore produce only **C44 / AC
candidates**: pairs that are non-joined, signature-equal to the depth reached, with no literal twin on the LCA chain
and no address witness within budget. Turning a candidate into a refutation needs a proof of non-convertibility (any
sound witness) and a proof of the absence of conversion to a twin substitution (or of address witnesses), e.g. by an
invariant. The R46 statement for the 38 hard pairs is likewise literal, not a conversion claim.

**Candidate-search tests.**
* **(a) Twin-blind deep-equal search.**
  * Generate pairs `C[x] / C[y]` with x, y distinct normal K-free forms of equal (ρ, σ) that are **not** twins (x v,
    y v have distinct normal forms), and pairs `C[x] / C[x′]` with x, x′ head-divergent and of equal BEKW state.
  * Use the R42 slot skeletons and random contexts ≤ 12 leaves.
  * Decide each with the C40′ pipeline at adaptive b.
  * Any deep-equal, non-joined pair whose ancestor chain (and multi-hole decompositions) has no literal twin is a
    **C44 candidate**. C44 is about convertibility, and the absence of a literal twin does not exclude conversion to
    some twin substitution. Then test AC on the candidate: search for an address witness within budget.
* **(b) The 18-leaf whole slice**, restricted to s3-hash-equal class pairs, sharded on lefford (≈ 1.3 × 10⁸ terms,
  2.7× the ≤ 17 run). It cannot reach C₀[P1] (20 leaves), so it is a pure C44 test. Also run a stratified sample of
  19–20-leaf terms, with C₀[P1] as positive control: the sampler must find it.
* **(c) Signature-collision search** among random head-divergent terms of 18–40 leaves: bucket by the lazy signature at
  b = 7 and K = 50, then examine non-joined collisions. This is a birthday search, more efficient than random pairs;
  R43's 30,000 random pairs found 0 frontier.
* **(d) Spiral-shaped candidates.**
  * Search for parameterised quasi-spirals: `E x ⟶* C[E′ x]` with `E′` and `E` agreeing on signature to depth 7. Use
    H8's spine-prefix machinery with a parameter.
  * Any hit gives a candidate C31 counterexample and a candidate C44 / AC counterexample at once.

### 3.2 The visibility core C49 (and its sibling C48)

**Evidence.** It is strong at small size: C49(24) holds on all ≤ 12 leaves and 738,147 / 738,191 at 13; C48 holds on
209 M contexts ≤ 16 leaves.

**Why it may fail anyway.**
* R52's verdict is that everything outside P\*A+ is "dynamics": an arity-2 hnf acting on, or applied above, the hole.
* The λI analogue is false.
* The hardest rows need more steps as size grows. Exposure rounds go 15 (≤ 13 leaves), 16–17 (C48 at 12) and 6,828
  head steps (C48 at 16). Whether this growth is bounded by a function of size has not been measured.
* The open W = `S (S S S) S (S (S S))` anchoring question is a live small candidate.

**Candidate-search tests.**
* **(a) Round-growth curve.** For the residual rows, plot max exposure rounds (C49) and head steps (C48) per size, from
  ≤ 13 to 15 on lefford with the **fixed** hv2 (budget and depth bug, R52 §2.3). A super-exponential jump marks the
  rows to inspect for hiding.
* **(b) Adversarial construction.** Take the halting self-reproducing heads of Stage 410 (C29) and the
  `S S (S X) X Y`-type growing hnf trees, thread an atom y through them, and test visibility. The goal is a
  w-carrying self-reproducing head (R52 §1.4) that outlives every budget.
* **(c) Settle W.** Prove that W anchors (gives a P\*A-style rule) or find the invariant that prevents anchoring. A
  never-anchoring proof would be the first non-visibility mechanism.

### 3.3 Multi-hole and heterogeneous fillings (MH)

**Evidence.** It is thin: R50 tested 4,000 multi-hole contexts. The Z-split reduction fails for `Z S Y` (P1, P2, P4),
and heterogeneous fillings were never tested.

**Test.**
* Run a multi-hole census, 2–3 holes, ≤ 12 leaves, uniform **and** heterogeneous fillings (P1/P2/P4 mixed).
* For each non-joined row, look for an exposure that separates the two fillings directly.
* Count the rows where only a chain through a uniform filling separates, and none directly.
* Risk: more likely a proof gap than a falsity, but it is unmeasured.

### 3.4 Q10

**Evidence.** It is strong (13.4 M terms ≤ 16 leaves and 100 k random terms of 20–100 leaves) and the risk is low.
Q10 can also be removed from the minimal set by gap 3.

**Test.** Run large-budget head normalisation on non-34 terms built from the slowest-hnf families: towers, sawtooth
engines, C29 heads at 30–200 leaves. Report the max head steps per size.

### 3.5 Twin-class completeness and arity: a light census run for this report

`scratchpad/s502/twin2.py`, laptop, using `probes/stage442_twins.nf` with a cap of 3,000 steps. It covers every normal
`S a b` with ≤ 14 leaves, bucketed by the normal form of τ v and of τ v w.

| leaves ≤ | S a b normal forms | τ v not normalised | arity-1 twin pairs | arity-2-strict buckets |
|---|---|---|---|---|
| 12 | 5,797 | 109 | 1 (P1) | 0 |
| 13 | 15,510 | 432 | 5 (P1, P2, P4, S S P1, S P1 S) | 0 |
| 14 | 41,834 | 1,587 | 9 (+ P3, S (S S) P1, S P1 (S S), S (S P1) S) | 1: `S S (S (S τ₁))` / `S S (S (S τ₂))`, τ = P1 |

**Primitive classes.**
* This reproduces G7's 9 classes ≤ 14 leaves exactly [checked in Python].
* The primitive classes are P1 (8 / 11 leaves), P2 and P4 (13), P3 (14). The rest are P1 in a context.

**Arity 2.**
* The one arity-2-strict bucket is P1 in the context `S S (S (S □))`. The hole is applied only after two arguments:
  `S S X v w ⟶ … ⟶ S τ w (v w) ⟶ τ (v w) (…)`.
* So it is a P1 substitution, not a new class.
* No primitive arity-2 twin exists among normalising `S a b` applications ≤ 14 leaves. The census enumerated only
  normal `S a b`; the reviewer extended it to `S a` forms (a ≤ 13 leaves, §2.3 gap 1) with the same conclusion.

**Filler class.**
* All 9 arity-1 pairs and the arity-2 pair have equal (σ, ρ) on both sides: σ ∈ {24, 13, 23, 25, 10}, ρ ∈ {1, 2, 3, 4}
  [checked in Python with `stage468_hnfaut.state`; reproduced by the reviewer]. This is the evidence for EQ (C52);
  Stage 503 should test (σ, ρ) equality on every twin pair found at 15–16 leaves.
* For example, P3 is (23, 3) and `S S P1` is (13, 3).

**Blind spot.**
* 1,587 of the 41,834 forms have τ v not normalising within the cap (arity-1 blind spot); at arity 2 the blind spot
  is 1,621 `S a b` forms (τ v w not normalised) and 579 `S a` forms. Twins among them (head-divergent twins) are
  invisible to normal-form bucketing.
* Deciding whether two such τ are twins is itself an instance of the word problem: twin classification is
  self-referential beyond the normalising regime.

**Tests.**
* Extend to 15–16 leaves on lefford, with τ v w and τ v w x buckets.
* For the non-normalising τ v, run the C40′ pipeline on all pairs within equal BEKW state and signature buckets. A
  non-normalising twin pair would be a new class with no H-side theory.

### 3.6 Ranking (most to least likely to be false or to hide a gap)

1. **C44** (with AC as its twin-free form). No independent evidence, imprecise statement (§2.3), and a concrete failure shape (parameterised
   quasi-spiral).
2. **C49 / C48** at large size: the λI analogue is false and the residual is pure dynamics. The small-size evidence is
   strong.
3. **MH (C53) and EQ (C52):** untested; likely a proof gap, not a falsity.
4. **Twin completeness / arity:** clean to 14 leaves; the blind spot is non-normalising τ v.
5. **Q10:** low risk, and avoidable.

---

## 4. Recommendation

### 4.1 Stop narrowing C47 by stratum rules

* P\*A covers 71.7 % of H-rejected P1 one-hole contexts ≤ 12 leaves and 66.3 % at 13. After R2s the residual share
  rises with exact size: 21.96 % (≤ 11), 27.3 % (= 12: 53,108 / 194,444), 30.75 % (= 13: 227,009 / 738,191)
  [measured, R51 / R52; the cumulative ≤ 12 figure is 25.9 % = 68,624 / 265,096; the 13-leaf residual was not
  re-checked by the R52 review].
* Every rule so far is a local regular rule. R52 shows that the residual is one dynamic ingredient that a local rule
  cannot express.
* More rules will shave constants, not close the gap. They also do not touch C44 or MH.

### 4.2 Stage 503 (compute, candidate search first): C44, AC and EQ

* §3.1 (a), (c) and (d) on lefford, plus the §3.5 extension to 15–16 leaves with arity 2 and 3.
* Checklist item: test EQ, that is (σ, ρ) equality, on every twin pair found at 15–16 leaves.
* A census produces candidates, not refutations (§3.1). The decisive outcomes are (i) a proof, for a candidate, of
  non-convertibility together with the absence of conversion to a twin substitution (or of address witnesses), e.g. by
  an invariant; or (ii) a non-vacuous twin-free population of deep-equal pairs (target ≥ 10³, found without twin
  seeding), all of which turn out to be twin substitutions. Outcome (ii) is evidence, not a theorem.
* Before running, state C44 in the precise form of §2.3 (arity, heterogeneous fillings, partial nodes), so that the
  test has a fixed target. AC, EQ and MH are registered as C51, C52, C53 in Stage 502; C44 keeps its number.
* Why first: C44 is the link with the least support. It is also cheap to probe with existing tools (c40p, lazysig,
  joiner). If a candidate is confirmed, all the C47 / C49 work answers the wrong question.

### 4.3 Stage 504 (theory + adversarial): the visibility core, aimed at its S-specific content

**Goal.** Either a hiding mechanism in S or the S-specific lemma that rules it out.
* **Adversary.** Use §3.2 (b) and §3.1 (d): thread an atom through C29-style self-reproducing heads and through
  parameterised quasi-spirals.
* **Theory.** Isolate what λI's `G G w` uses that S forbids. Candidates:
  * BEKW Thm 14 (no literal spiral);
  * C31 (its convertibility version);
  * C50 (no mute no-hnf term);
  * size monotonicity together with top-termination (Waldmann).
* **The target lemma** has the form: "if an atom stays forever outside every persistent address, the term has a
  convertibility-level spiral". It would reduce C49 / AC to C31.
* That reduction is itself a valuable result, because C31 has independent support (H8) and the literal case is a
  theorem.

### 4.4 In parallel (kernel, small)

These items turn the architecture itself into kernel statements:
* **The address lift** (§1.4), then **`decidable_of_AC`.** If every pair has a join within n steps or an address
  witness, then `Joinable` is decidable (`Nat.find` over the combined search). Include address witnesses with BEKW and arity leaves (§1.4 (ii), (iii)).
* **`exposed_of_atom_address`** (R52 §2.2) and the R2s `pA` rule, as R52 recommends.

### 4.5 Candidly: can this line close RTA #97?

**What the line has achieved.** Kernel-sound witness types (signature conflicts, BEKW state, addresses, item / NP
lifts, automata) and, for twin substitutions, a complete decision on L(H) ∪ P ∪ P\*A (one hole) in the kernel. The
remaining content is a completeness conjecture (AC, or C44 + EQ + C49 + MH). AC ⇒ decidability is immediate, but AC is
a restatement of the open problem for one witness family, not a reduction of it. Its value is that it is twin-free and
concrete. What is decided around it:
* signature conflicts (semi-decided: every conflict is found);
* certifiability (a regular language);
* the joinable half of twin substitutions;
* a large regular stratum of the non-joinable half;
* every known hard pair (the 97 deep-equal pairs and the (P Q)ⁿ, C₀ and tower families in the kernel; R42's 845 by
  Python-checked certificates).

**What it has not achieved.** It has no proof idea for the core:
* The core is a Böhm-tree-type completeness theorem for S, with bottom-up addresses.
* Its λI analogue is false, so the proof must use something specific to S. The only S-specific facts in hand that
  could forbid hiding are Thm 14, C31 (open) and C50 (open).
* I do not see a route from the current regular-stratum technology to the core. The stratum rules are local, and the
  residual is not.

**What a full solution still needs.**
1. A proof of AC, or of C44 + EQ + C49 (for every primitive class) + MH. Realistically this goes through a C31-type
   no-spiral theorem at the convertibility level, or through a new invariant that tracks a parameter across
   self-reproducing heads.
2. Precise forms of C44's twin notion (arity, heterogeneous, partial).
3. Formal links that are only paper now: the general R33 path ⇒ witness translation, and C49 ⇒ C47.
4. Either Q10, or C44 stated over partial signatures.

**Honest odds.**
* Producing a confirmed C44 / AC candidate or a hiding mechanism (Stages 503 / 504) is plausible within a few stages,
  and either result would be decisive information, once a candidate is backed by a proof (§3.1).
* A proof of the core is a research problem of the same order as the original question. The reduction's value is that
  it is now concrete, twin-free (AC), and has a known failing analogue (λI) that isolates the S-specific ingredient.

---

## 5. Files

* This report: `docs/rta97-r53-synthesis-2026-12-12.md` (committed in Stage 502).
* Light computation: `/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/s502/twin2.py`
  (twin buckets, arity 1 and 2) and `.../s502/rhst.py` (σ, ρ of the pairs). Uses tracked `probes/stage442_twins.py` and
  `probes/stage468_hnfaut.py`, read-only. Runtime: ≤ 14 leaves in 149 s on the laptop. No lefford use and no processes
  left running. Reviewer scratch: `.../scratchpad/s463/r53rev/` (`tw14.out`, `sa2.py`, `sa2_13.out`).
* Stage 502 edits only this report, `docs/rta97-notes.md` §95, `LAB_NOTEBOOK.md` and `STATUS.md`.

---

## Review note (2026-12-12)

Independent adversarial review (reviewer's own code, `scratchpad/s463/r53rev/`: `tw14.out`, `sa2.py`, `sa2_13.out`;
laptop only, peak about 1.05 GB, nothing on lefford): 1 blocking, 4 important, 12 minor, all applied. Verdict: sound in
architecture. Every `[kernel]` name cited exists and states what R53 says (`exposed_of_atom_address` does not exist and
R53 says so); the implication chain, AC's three witness forms and the ledger check out. Reproduced exactly: the twin
census at 12, 13 and 14 leaves (5,797 / 15,510 / 41,834 normal `S a b`; 109 / 432 / 1,587 not normalised; 9 arity-1
buckets at 14; one arity-2-strict bucket), and the (σ, ρ) values of the 10 pairs. Applied: B1 (an arity-2 twin is not
always an `S a`: the arity-2-strict pair is an `S a b` with σ = 13, a P1 substitution; the review's `S a` search over
all normal a ≤ 13 leaves found only P1 / P2 / P4 substitutions; "with σ ∈ A1" dropped), I1 (EQ added to the minimal
open set, registered C52), I2 (computation yields C44 / AC candidates, not refutations; §3.1 (a) fixed; decisive
outcomes of Stage 503 stated), I3 (candour paragraph: AC ⇒ decidable is trivial, AC is a completeness conjecture like
C33′, signature conflicts semi-decided), I4 (the λI remark is an analogy), minors m1–m12 and the optional address-lift
formulation (§1.4).
