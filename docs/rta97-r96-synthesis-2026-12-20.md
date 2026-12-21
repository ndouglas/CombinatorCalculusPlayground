# R96 (Stage 569): the RTA #97 dependency graph after Q10, top termination, conservation, AR and h14 became kernel theorems — what changed, what is now cheap, and how far the programme still is

**Scope.** This is the Stage 569 brief (R96). It is a synthesis, not new mathematics, apart from one new sketch,
Lemma RD (§3.2), registered as **C107**. Sources: R75 (the map), R80–R95 as corrected by their reviews (R92 §2.4 as
corrected by review m2), notes §140–§161, STATUS.md, and the library at main = 07e3142.

**Deliverables** (untracked): this file, plus `probes/prototypes/stage569/Check.lean` and `Check.out`. The check file
is one `lake env lean` run under `memguard.sh 12000 timeout 600`: exit 0, 2.1 s, 0.60 GB RSS. It `#check`s every
theorem name cited below, prints the axioms of the nine headline theorems, and elaborates two composition `example`s
(§5). There are no commits, no tracked-file edits, no library edits, no subagents and no lefford use. **Not reviewed.**

**Labels** (as in R75–R95):
* **[kernel]**: a library theorem with axioms ⊆ {propext, Quot.sound}.
* **[kernel, mod X]**: a library theorem that takes X as a hypothesis.
* **[paper, Rnn, reviewed once]**.
* **[sketch, R96]**: new here, not reviewed.
* **[conjecture Cn]**, **[refuted]**, **[measured, capped]**.
* **Δ** marks a status that changed in Stages 559–568.

**Footing.** Library `Term` is S/K with no atoms. `KFree` means pure S. The project's `TopTerm`
(`Descent.lean:141`) is Waldmann's top termination specialised to **head** reduction from K-free head-divergent
engines. Paper results "modulo TopTerm" use it with an inert atom, by the mirror a ↦ S (R80 review n4). That mirror
step is [paper, elementary] and is not in Lean. `HnfOracle` is classically inhabited (`probes/lean_checks/OracleNonempty.lean`,
outside the library, uses Classical.choice). RTA #97 is a classical question, so a statement "[kernel, mod HnfOracle]"
is classically unconditional.

---

## 0. Verdict

* **RTA #97 is open.** Q10 being a theorem (`R95.q10_iff`, no hypotheses) settles head *normalisation*. It says nothing
  about the convertibility of head-*divergent* terms, which is where the whole residual lives.
* **Stages 559–568 removed every external hypothesis from the top half of route T.**
  * Q10, the (S2) stratum and the signature-totality link are unconditional.
  * C91 holds over hnf bisimulations with no hypotheses.
  * `TopTerm`, `h14` and conservation are kernel facts, or follow from `HnfOracle`.
  * Every paper result that was "modulo TopTerm" now has that footing discharged, up to the atom-mirror step.
  * AR (arity collapse) is in the kernel.
* **What is left is purely mathematical.** Two open universal statements carry all the content:
  * **C44′**: deep-equal non-convertible pairs are twin fillings.
  * **C47∞**: C47 ∧ MH (H-rejected twin fillings are non-joinable) for **every** arity-1 twin pair.
* **Three smaller gaps sit beside them:**
  * (S1) in general is [paper, R33]. A kernel port is a one-stage job.
  * The r.e.-witness/irreducibility gap of R92 m2. If C47∞ is proved in its all-pairs form, the gap is void. If it is
    proved only for irreducible pairs, the gap reduces to **Lemma RD (C107)** [sketch, R96]: H-rejection is preserved
    when a hole is refined by the context of a twin decomposition. That is also a one-stage job.
  * The INF ⇒ hnf-bisimulation link for C91 is [paper]. It is **off the decision path**.
* **Neither C44′ nor C47∞ has a proof idea.** Neither is a plausible next breakthrough (§4).

---

## 1. The top of the reduction (current)

**L0** [paper, trivial; R53 §1.1; kernel pieces `conv_iff_joinable`, `stepsDecidable`]. RTA #97 is decidable if every
non-joinable pair of K-free terms has a witness from an r.e. family of sound certificates: run join search and witness
search in parallel. The kernel already has the schema form for the address family, `AddressAC.decidable_of_AC :
ACd → … → Decidable (Joinable t u)`. AC (C51) itself is false modulo PP and Proposition T (R69, four gaps; unchanged).

**Route T: the strata.** A non-joinable pair (t, u) falls into one of three strata:
* **(S1) signature-different.** A finite R33 conflict path `(B j | A P)* · (st | arity)` is a nested instance of four
  kernel lemmas: `HnfSep.not_joinable_hnf_args` (B), `HnfSep.not_joinable_of_outer_st34` (A),
  `HnfAut.not_joinable_of_st_ne` / `not_joinable_hnf_arity` (leaf). Status: [kernel schema]. That every path is a
  witness is [paper, R33] (unchanged).
* **(S2) Q10-partial** (some node of state ≠ 34 has no hnf, so the signature is partial). **Δ: empty, unconditionally.**
  `R95.q10_iff` [kernel, no hypotheses] gives st ≠ 34 ⇒ ¬¬HasHnf (`R95.q10_head_nn`), and classically HasHnf.
  Was: empty modulo `q10_iff`'s hypotheses (HnfOracle, TopTerm, h14 until Stage 566; TopTerm alone in Stage 567).
* **(S3) deep-equal** (equal total signatures). C44′ converts the pair to a twin filling (C[τ⃗¹], C[τ⃗²]), with C
  multi-hole and each hole an irreducible arity-1 free-atom twin pair, heterogeneous across holes.
  * Witnesses transfer back through reducts: `AddressAC.address_lift`, `not_joinable_of_steps`, CR [kernel].
  * H-accepted C ⇒ the fillings are joinable: `C45.joinable_of_Hacc` [kernel].
  * H-acceptance is decidable: `C45.certified_iff_Hacc`, `decCertified` [kernel].
  * H-rejected C ⇒ the fillings are not joinable: **C47** (one hole) / **MH** (several holes).

---

## 2. Task 1: the graph

### 2.1 Tree

Each arrow "X ⇐ Y" means Y implies X. **Δ** = status changed in 559–568. "∎" = no open hypothesis below this point.

```
RTA #97 decidable
 ⇐ L0                                                   [paper, trivial; conv_iff_joinable, stepsDecidable]  ∎
   + every non-joinable K-free pair has an r.e. sound witness:
   ├─ (S1) signature-different                          [kernel schema; general soundness paper R33]   → §3 item S1
   ├─ (S2) partial signatures: EMPTY                    Δ [R95.q10_iff, no hyps; + classical ¬¬-elim]  ∎
   │     signature totality / deep-equality link       Δ [kernel R95.q10_iff + q10_head_nn]           ∎
   └─ (S3) deep-equal pairs
        ⇐ C44′  ∧  C47∞  ∧  r.e.-ness of the twin witness
        │
        ├─ C44′                                         [conjecture]  (no proof idea)
        │    ⟺ C104 ∧ C44′cc                            [paper, R92, elementary]
        │    C44′cc ∧ C88 ⟺ C88 ∧ C102 ∧ C103            [paper, R92 Thm C, case split; footing: Theorem H [R55],
        │                                                 item fact Δ (now kernel mod HnfOracle + mirror)]
        │       C88 ⟺ C93                               [paper, R83, no hypothesis]
        │       (iii) mixed escape ⟺ ¬C88               [paper, R92 Thm M, no hypothesis]
        │       C93 ⟸ C95 ⟺ C97                         [paper, R84 Thm 2 / R87 Prop E; Δ TopTerm footing
        │                                                 discharged: R95.topAcc + mirror; was "mod TopTerm"]
        │       C95, C96–C99                            [conjecture]  (Prop 11: no homomorphic finite cert.)
        │       C102 head-hole, C103 infinite F         [conjecture; case split, not a reduction]
        │    C104 ⟸ C104(core) ∧ WF(item peeling)       [sketch, R80 §2.4]
        │    AR: twin-generated at any arity ⇒ irreducible arity-1 holes
        │                                               Δ [kernel: ARCollapse.ar0, c100, ar (¬¬ form),
        │                                                  ar_of_em (takes EM on R56Reducible as a hypothesis)]
        │       conservation (WN ⇒ SN, CL(S)+atoms)     Δ [kernel: ARConserv.conservation]
        │       C101, C(y) ⟺ tower, collapse, (Sxy,Sxy) cell
        │                                               Δ [kernel: R91C.c101, R91C.cy_iff_tower, R91AE.collapse,
        │                                                  ARCell.cellSxy]
        │    deep-equal ⇒ INF-equal                     Δ [paper, R80; no longer mod Q10's hypotheses]
        │    INF-equal ⇒ deep-equal (C91)               Δ [kernel over hnf bisimulations, no hyps: R95.c91;
        │                                                  INF ⇒ hnf-bisim link paper]  — off the decision path
        │
        ├─ C47∞ := C47 ∧ MH for every arity-1 twin pair [conjecture; components below]
        │    per pair, H-accepted: joinable              [kernel C45.joinable_of_Hacc]  ∎
        │    one hole, PP route: C73(pair) ∧ non-nested  [kernel TwinPP.not_joinable_of_pairOK]
        │    one hole, A* route: TF_s ⇒ H_s, MV4         [kernel TwinPStar.theoremAStar, lemmaPStar,
        │                                                  TwinLemmaB.corB1_nest, tf_of_h1]
        │       on (N)-contexts                         [kernel TwinPropN.corN1, notJoin_of_N, propL, lemmaT]
        │       C77 at every TT side                    [refuted: NotC82.theta_family]
        │       C77 / C78 at P1–P4                      [conjecture]
        │       C87 (H₁ ∨ H₂ on twin-free H-rejected C at every TT pair), C87^PP, C87′   [conjecture]
        │       2NTF contexts: C73^{2NTF} (PP only)     [conjecture; C74 refuted TwinPStar.c74_P1234]
        │    per-pair facts TT = C79                     [kernel on the schemas Θ, Ω_k, K, T, U, V: TwinTT.tt_theta, …;
        │                                                  shape + MV4 paper R76 for C44′'s pairs; open outside]
        │       C80 (schema coverage) ⇒ TT              [paper, R76]; C80 [conjecture; census ≤ 21 leaves]
        │    MH heterogeneous: MH^A (het. Lemma P*, het. Theorem A*, C76^H) ∧ NN^H ∧ C73^{H,2NTF}
        │                                               [sketch R75 §3.4 / conjecture]
        │
        └─ r.e.-ness of the twin witness (R92 m2)       [open as a gap; see §3.2]
             trivial if C47∞ is proved for ALL arity-1 twin pairs (twin-ness r.e., H-rejection decidable)
             if proved only for IRREDUCIBLE pairs: needs (a) R56-irreducibility decidable/co-r.e.-free, or
             (b) Lemma RD = C107                        [sketch, R96, §3.2]
             (a) ⇐ C84 (offset law) + computable nfs    [conjecture C84; paper link]
```

### 2.2 Node table: open and kernel nodes, with remaining hypotheses

| node | statement (pointer) | status after Stage 568 | hypotheses still carried |
|---|---|---|---|
| L0 | r.e. sound witness family ⇒ decidable | [paper, trivial] | — |
| (S1) general | every finite conflict path separates | [kernel schema; general: paper, R33] | — |
| (S2) | partial-signature pairs | **Δ empty** [kernel `R95.q10_iff` + classical] | none (Fig. 14 read through R32 transcription) |
| Q10 | `∀ t, KFree t → (st t = 34 ↔ NoHnf t)` | **Δ [kernel] `R95.q10_iff`** | none |
| hnf half | st ≠ 34 ⇒ ¬¬HasHnf | **Δ [kernel] `R95.q10_head_nn`** | none (∃-form: classical, or C106) |
| head top termination | `KFree (G b) → TopAcc G b` | **Δ [kernel] `R95.topAcc`**; `noInfRootChain` | none; standardisation to all reductions not formalised (not used) |
| `TopTerm` (∃ n) | Descent.lean:141 | **Δ [kernel, mod HnfOracle] `R95.topTerm_of_oracle`**; `topTerm_of_markov` | HnfOracle (classically inhabited) |
| h14 (BEKW Thm 14, left spine) | `∀ t, KFree t → ¬ ArgSpiral t` | **Δ [kernel] `R93Spiral.h14`** | none |
| item fact / streams | every K-free no-hnf term has a permanent-item stream | **Δ [kernel, mod HnfOracle]**: `exists_stream O (R95.topTerm_of_oracle O)` (elaborated, §5) | HnfOracle; with atoms: mirror [paper] |
| Theorems B / C for terms, Exposure | ItemGrowth, Descent, Exposure | **Δ [kernel, mod HnfOracle]** (were O + TopTerm + h14) | HnfOracle |
| C91 | hnf-bisimilar ⇒ equal states | **Δ [kernel] `R95.c91`, `c91_witness`** | none; INF ⇒ hnf-bisim link [paper] |
| deep-equal ⇒ INF-equal | R80 §2.1 | **Δ [paper, R80]**, Q10 premise now kernel | INF semantics' TopTerm footing: discharged + mirror |
| conservation | WN ⇒ SN for CL(S) + atoms | **Δ [kernel] `ARConserv.conservation`** | none |
| AR₀, C100, AR | arity collapse | **Δ [kernel] `ARCollapse.ar0`, `c100`, `ar` (¬¬)** | AR un-negated needs EM on `R56Reducible` (`ar_of_em`) |
| C101, C(y) | Sxy residual = towers | **Δ [kernel] `R91C.c101`, `cy_iff_tower`** | none |
| depth certificates | Theorem U, L, U′, PRL | **Δ [kernel, certificate form]** (Stage 559) | adepth form [paper] |
| Theorem M, Lemma E′, Prop F, Theorem C | R92 | **Δ [paper, R92]**, footing (item fact) now kernel mod HnfOracle | Theorem H [R55], R80 semantics, mirror |
| C95 ⇒ C93, R84 Thm 2, R87 Prop E, R85 (O) | | **Δ [paper]**, "mod TopTerm" discharged (topAcc + mirror) | mirror [paper] |
| H1 (emission, R55) | | **Δ [paper]**, Q10 and TopTerm conditions discharged | — |
| R88 §2.4 finite branching; R80 Lemma E wording | | **Δ [refuted]** (P₀ a; R92) | — |
| WF of the dichotomy recursion | | **Δ dropped** as a prerequisite (R92) | — |
| **C44′** | deep-equal non-convertible ⇒ twin filling | [conjecture] | — |
| C104, C102, C103 | C44′ case split | **Δ registered** [conjecture] (Stage 565) | — |
| C88 ⟺ C93 ⟸ C95 ⟺ C97; C96, C98, C99 | No-Escape family | [conjecture] | — |
| C89, C90, C88′ | | [conjecture] | — |
| **C47, MH** (→ C47∞) | H-rejected ⇒ non-joinable | [conjecture]; kernel per pair at P1–P4 and Θ (`TwinH2Theta.sep_all`) | — |
| C73, C73^{2NTF}, C73^H | PP completeness | [conjecture] | — |
| C76, C77, C78 at P1–P4 | | [conjecture]; every-TT-side form **refuted** (§140) | — |
| C87, C87^PP, C87′ | one-hole completeness, repaired | [conjecture] | — |
| TT = C79, C80, C84 | twin-side typing, schema coverage, offset law | [conjecture]; TT kernel on schemas | — |
| MH^A, NN^H | heterogeneous A* route | [sketch R75] / [conjecture] | — |
| r.e. witness / irreducibility | R92 m2 | [gap]; **C107** [sketch, R96] closes it modulo C47∞(irr) | — |
| C105, C106 | constructive hnf extraction | **Δ registered** [conjecture / open question] | constructive only; irrelevant to RTA #97 |
| AC = C51 | address-witness completeness | false modulo PP + Prop T (4 gaps) | — |

### 2.3 Everything whose status changed in Stages 559–568

1. **Q10** went from [kernel, mod HnfOracle + TopTerm + h14] (Stages 550–566) to [kernel, mod TopTerm] (Stage 567,
   `R94.q10_iff_top`) to **[kernel, no hypotheses]** (`R95.q10_iff`). `Q10.q10_iff`, `Q10.q10_iff_nh` and
   `R94.q10_iff_top` are unchanged and still carry their binders. `R95.q10_iff` supersedes them.
2. **Everything that was "modulo `q10_iff`'s hypotheses" is now unconditional.** That covers:
   * (S2) empty;
   * signature totality, i.e. the deep-equality/signature link of R92 m2;
   * deep-equal ⇒ INF-equal (R80);
   * the Q10 half of H1 (R55/R80);
   * the R80 Escape-Theorem footing;
   * `q10_terms` / `q10_head_nn` (`R95.*`);
   * C91.
3. **C91** went from [kernel, mod q10_iff hyps] (`C91.c91`, Stage 554) and [kernel, mod TopTerm] (`R94.c91_top`) to
   **[kernel, no hypotheses]** (`R95.c91`, `R95.c91_witness`). The INF ⇒ hnf-bisimulation link stays [paper].
4. **Head-reduction top termination** went from [literature, Waldmann 1998; hypothesis `TopTerm`] to
   **[kernel] `R95.topAcc`**. `TopTerm` itself is [kernel, mod HnfOracle] via `R95.topTerm_of_oracle`, or
   `topTerm_of_markov`. No library theorem remains conditional on `TopTerm` or `MarkovHead` (R95 m1).
5. **h14** went from [literature, Waldmann 2000] to **[kernel] `R93Spiral.h14`**. The nine `_nh` corollaries are kernel.
   Theorem B for streams is hypothesis-free. `h14` is superfluous on the Q10 line (R94 m1).
6. **Theorems B / C for terms, `exists_stream`, Exposure, and the item fact** went from mod O + TopTerm + h14 to
   **mod HnfOracle only**. The composition `exists_stream O (R95.topTerm_of_oracle O)` elaborates (§5).
7. **Paper results "modulo TopTerm" now have that footing discharged**, by `R95.topAcc` plus the [paper] atom mirror
   (classically, via the oracle):
   * R84 Theorem 2 and C95 ⇒ C93;
   * R85 (O);
   * R87 Proposition E (C95 ⇒ C97) and minimum members;
   * R92 Lemma E′, Proposition F and Theorem C (item fact);
   * the R80 n4 Escape step;
   * identification of the node-wise INF semantics with Waldmann's INF (R80 n4, R92 footing).

   Their labels stay [paper]. Only the hypothesis is gone.
8. **Conservation** (WN ⇒ SN, CL(S) with atoms) went from [literature] to **[kernel] `ARConserv.conservation`**.
9. **AR₀, C100** went from [paper, mod conservation] to **[kernel]**. **AR** became **[kernel, ¬¬ form]**, and
   `ar_of_em` gives AR given EM on `R56Reducible`. C101, `cy_iff_tower`, R88 Prop 1, `collapse` and `cellSxy` went
   from [Lean prototype] to **[kernel]**.
10. **Depth certificates**: Theorem U, Theorem L, Theorem U′ and PRL went from [Lean prototype] to **[kernel,
    certificate form]** (Stage 559).
11. **Refuted** (R92): R88 §2.4's finite branching and R80's Lemma E wording. Their replacement, Lemma E′, is [paper].
12. **Registered**: C100 (and proved in the same span), C101 (and proved), C102–C104 [conjecture; case split],
    C105 [conjecture, constructive], C106 [open question, constructive]. **Dropped**: well-foundedness of the
    dichotomy recursion as a prerequisite.
13. **R92 m2's list.** Of its items, Q10's external hypotheses and the `q10_iff` link are **closed**. The other three
    are **unchanged**: the r.e. witness family / irreducibility, (S1) general, and AR's existence-only (¬¬/EM) form.
    The ¬¬/EM form is harmless for classical decidability.

**Unchanged**:
* C44′ and its whole sub-tree (C88–C99, C102–C104);
* C47/MH and their sub-tree (C73, C73^{2NTF}, C76–C78 at P1–P4, C87, TT/C79, C80, C84, MH^A, NN^H);
* (S1) general;
* AC.

The one remaining Q10 caveat is not mathematical: reading `q10_iff` as BEKW's *printed* Fig. 14 rests on the R32
transcription (rows 22–33, ∞ hand-copied).

---

## 3. Task 2: what the new kernel tools make cheap

### 3.1 Per open node

* **(S1) in general (R33 paper → kernel).** **Cheap, one stage.** The four schema lemmas exist, and a conflict path is
  a finite word.
  * The kernel form is an inductive `ConflictPath t u` with one constructor per schema lemma, a theorem
    `ConflictPath t u → ¬ Joinable t u` proved by induction, and a Boolean checker over recorded head-step paths.
  * Q10 now makes it total: every state-≠-34 node has an hnf, classically.
  * Nothing new is mathematically needed: R33 already gives the nesting argument.
  * Impact: it removes one [paper] link from the top of route T. It does not touch the bottleneck.
* **The r.e. witness family / irreducibility (R92 m2).** **Cheap modulo C107**, which is new; see §3.2.
  * Conservation and AR alone do not decide R56-irreducibility. `R56Reducible` is a finite disjunction over
    decompositions of hole pairs, each `R56Twin`, which is Σ₁. So reducibility is r.e. and irreducibility co-r.e.
  * Deciding `R56Twin` would need deciding normalisation of `x c₁ (c₂)` with inert atoms. Conservation turns WN into
    SN but does not decide WN. Waldmann's decidability of normalisation is for closed S-terms and is not in the kernel.
  * C84 (the offset law) would give a decidable test for NfTwin1 pairs, but it is a conjecture.
  * Lemma RD **bypasses the question**: it shows C47 ∧ MH for irreducible pairs implies them for every R56 twin pair.
    The witness can then use any twin pairs.
* **INF ⇒ hnf-bisimulation link (C91's last [paper] step).** **Moderate (1–2 stages).** INF is not formalised. The link
  needs a node-wise INF (permanent items via `exists_stream`, now mod HnfOracle only) and a proof that INF-equality is
  an hnf bisimulation. **Impact on RTA #97: none on the decision path.** Route T and the strata are defined by
  signatures, not INF. C91 matters only for the Escape Theorem's "deep-equal family" (R80) and for C44′-over-INF.
* **C105 / C106 (constructive hnf extraction).** **Impact: none** for RTA #97, which is classical. Tractability is
  unknown: it is a question of Markov's rule for CIC + propext + Quot.sound. Moot for the library.
* **Atom mirror for TopAcc, and the item fact with atoms.** **Cheap, one stage.**
  * `TopAcc` for terms over {S, a} follows by substituting S for a: head steps and root chains are substitution-stable
    when a is not at the head.
  * This would make the "footing discharged" of §2.3 item 7 a kernel statement rather than kernel + paper.
  * Impact: small. It hardens the R84/R87/R92 footing; their own arguments remain paper.
* **Kernel ports of R83 Theorem 1 (C88 ⟺ C93), R84 Theorem 2 and R92 Theorem M/C.** Their hypotheses are now available.
  Each still needs node-wise INF in Lean. That is moderate work (2–3 stages), and its impact is rigour only. It is
  not progress on C44′.
* **C102 (head-hole C44′).** **Not cheap.** The AR toolkit (Lemma η, Theorems 1/2, RT, C101, all kernel) analyses
  *joinability* of `R a⃗` vs `R′ a⃗`. C102 is about *deep-equal non-joinable* head-hole pairs. No kernel tool
  transfers. The cheap step is **measurement**:
  * R88's `c90_search` was insensitive below 19 leaves (R88 m2).
  * A head-hole census with a positive control (C₀[P1]'s block pair, a known C102 instance) at |R| + |R′| ≥ 19, where
    twins exist, would be the first sensitive test of C44′ since R80.
* **C88 / C95 / C97.** **Not cheap.** Proposition 11 rules out homomorphic finite certificates. No descent is known.
  `TopTerm` was the only external footing, and it is gone; the content is untouched.
* **C103, C104.** **Not cheap.** No tool, no measure.
* **C47∞ components.**
  * **MH^A, heterogeneous Lemma P\*.** **Moderate, about one stage.** The kernel `lemmaPStar` / `theoremAStar` are
    multi-hole but homogeneous (`toCtx` sends every hole to one τ). The heterogeneous form needs a multi-substitution
    `TwinPP.lemmaL` with one M-automaton mark (R75 §3.4(a)). That is a statement about the 40-state M table, so it is
    finite and mechanical.
  * **C73^{2NTF}**: a uniform PP family for the C74 wrappers `S (S (S τ¹) (S τ²)) y`. **Moderate**; R75 rated it 0.2
    in five stages.
  * **C87 / TT / C80.** **Not cheap.** TT outside the schemas is a classification of twin pairs. The census reaches
    21 leaves with a 5.35 % blind spot.

### 3.2 Lemma RD (C107): the irreducibility gap reduces to a context-composition lemma [sketch, R96, not reviewed]

> **C107 (Lemma RD).** Let C be a multi-hole context and, for each hole i, let τᵢ¹ = Dᵢ[σ⃗ᵢ¹], τᵢ² = Dᵢ[σ⃗ᵢ²] be an
> R56 decomposition of a normal R56 twin pair (`R56Rel`). If C is H-rejected (¬`Certified`), then so is C∘D⃗ (the
> context with Dᵢ plugged into hole i).

*Sketch.*
1. **Some hole of each Dᵢ is unapplied in Dᵢ.** Decompose all the way to irreducible pairs; the process terminates
   because sub-pairs are proper. By AR (¬¬, which is classically harmless) these are arity-1 twins. If every hole of
   Dᵢ were applied in Dᵢ[y⃗], the heterogeneous "applied holes ⇒ joinable" fact (R58 (T2), [paper, easy]) would give
   τᵢ¹ ↓ τᵢ². That contradicts normal, distinct τᵢ.
2. **Dᵢ[y⃗] with atoms is normal.** Every redex of it is a redex of Dᵢ[σ⃗].
3. **Project reductions of C∘D⃗ onto C.** Take a reduction of (C∘D⃗)[y⃗] = C[D⃗[y⃗]]. Each step either is a step of the
   C-part, also a marked step of C, or lies inside an *applied* descendant of a Dᵢ-block. A block that is never
   applied is never a redex part above its root, because it is normal and in argument position, so it stays literal.
   Hence every reduct W projects to a reduct C′ of C. At a hole of C′ that is unapplied, W holds a literal Dᵢ[y⃗],
   which contains an unapplied y.
4. **Conclude.** C is not certified, so every C′ has an unapplied hole. Hence every W has an unapplied D-hole, and C∘D⃗
   is not certified. ∎ (sketch)

*Use.* Let the witness family consist of an H-rejected C, hole pairs that are arity-1 twins (any, which is r.e.), and
conversion paths to the fillings. This family is r.e.: twin-ness and conversion are r.e., and H-rejection is
decidable. It is sound given C47∞(irr), where (irr) means C47 ∧ MH for irreducible pairs:
* decompose each hole pair (classically) into irreducible arity-1 pairs;
* C107 keeps C∘D⃗ H-rejected;
* MH(irr) separates.

*Is this a strict reduction?* No. Given C107, C47∞(irr) ⟺ C47∞(all), and the converse is trivial. C107 is a **bridge**
that removes the decidability requirement. It does not shrink the open content. It makes R92 m2's options (a)
("C47/MH for every pair") and (b) ("irreducibility semi-decidable") unnecessary as separate items.

*Gaps.*
* Step 3 is the standard residual/projection argument, but it is not written for the kernel's marked `CSteps`.
* Step 1 uses AR's ¬¬ and the heterogeneous (T2), which is [paper, easy].

The kernel route is `Latent.Certified`, `C45.certified_iff_Hacc`, and a `fill`-composition lemma.

### 3.3 Ranking: impact on RTA #97 × tractability

Impact is measured against the open core {C44′, C47∞}. Tractability is P(closed in one or two stages); these are
honest guesses, not computed.

| rank | node | impact | tractability | score | concrete next step |
|---|---|---|---|---|---|
| 1 | **C107 (Lemma RD)** → the r.e. witness gap | 0.35: closes one of R92 m2's three structural gaps; L0 then needs only C44′ + C47∞(irr) | 0.7 | 0.25 | Kernel module: `fill` composition for `Ctx`, the projection lemma (unapplied literal blocks persist under `CSteps`), heterogeneous AppliedHoles ⇒ joinable, then `¬Certified C → ¬Certified (C∘D⃗)`; non-vacuity on κ / `S (S S) κᵢ` (the R56-reducible pair of `ARCollapse.sxy_reducible`) |
| 2 | **(S1) general in the kernel** | 0.2: last paper link at the top of route T | 0.9 | 0.18 | `ConflictPath` inductive over the four schema lemmas plus a soundness theorem by induction; the R33 checker's paths for the 13-leaf census replayed as `decide` instances |
| 3 | **C102 sensitive census** (C44′ evidence) | 0.5: a counterexample kills route T as stated; a clean sensitive pass is the first non-trivial C44′ evidence since R80 | 0.3 (as information) | 0.15 | Head-hole pairs R a⃗ / R′ a⃗ (k ≤ 2, atoms) with \|R\| + \|R′\| from 19 to 24, deep-equal by the R33 signature with atoms; positive control C₀[P1]'s block pair (must be flagged); every flagged pair tested for twin-generation (AR shapes, `c101` classes) |
| 4 | **MH^A: heterogeneous Lemma P\* / Theorem A\*** | 0.3: turns half of MH's sketch into kernel | 0.4 | 0.12 | Multi-substitution `TwinPP.lemmaL` (one mark, fillers of M value 4), then `lemmaPStar` with a filler per hole; test on R63's heterogeneous population pairs |
| 5 | **C73^{2NTF}** (uniform PP for the C74 wrappers) | 0.25 | 0.35 | 0.09 | A parametric PP automaton for `S (S (S τ¹) (S τ²)) y` and its right-spine wrappers at every TT schema pair, kernel-checked through `not_joinable_of_tab` for parameters ≤ some N |
| 6 | atom mirror for `TopAcc`; item fact with atoms | 0.05 | 0.9 | 0.05 | `GT`-level substitution lemma for root chains; `exists_stream` corollary over {S, a} |
| 7 | C87 / TT outside the schemas (C80 at 22 leaves) | 0.3 | 0.1 | 0.03 | C80 census at N = 22 on lefford with the blind spot reduced, then the offset law C84 at the new pairs |
| 8 | INF ⇒ hnf-bisim (C91 link) | 0.02 | 0.4 | 0.01 | Node-wise INF over `exists_stream` streams; INF-equality ⇒ `C91.HnfBisim` |
| 9 | C88 / C95 | 0.5 | 0.02 | 0.01 | Non-homomorphic (configuration) certificates for the t_k family (R85 left this route open) |
| 10 | C103, C104 | 0.4 each | 0.02 | 0.01 | C103 on the 48 ten-leaf `settle` candidates, filled with twin / conditional pairs |
| 11 | C105 / C106 | 0 | ? | 0 | none for RTA #97 |

Items 1, 2 and 6 are **bookkeeping**: they move nothing in the open core. The substantive items are 3–5 and 7–10,
and all of them are hard.

---

## 4. Task 3: the honest distance

With the kernel as it stands (Q10, head top termination, h14, conservation, AR, C91 over hnf bisimulations,
H-acceptance joins, the per-pair separation theorems), plus the reviewed paper links (L0, R33's conflict-path
soundness, witness transfer through reducts), the smallest set of open statements that would decide the word problem
for S is **{C44′, C47∞}**:
* **C44′**: every deep-equal non-convertible pair converts to a heterogeneous multi-hole filling of irreducible
  arity-1 twin pairs.
* **C47∞**: for every arity-1 twin pair and every H-rejected multi-hole context, the two fillings are non-joinable.

If C47∞ is proved only for irreducible pairs, add C107 [sketch]. Everything else is either kernel or reviewed paper.

Neither statement has a proof idea. Each is a universal classification:
* C44′ says the deep-equal region is twin-generated. Its case split C88 ∧ C102 ∧ C103 ∧ C104 only relocates it: C88
  ⇐ C95 is blocked by Proposition 11, and C102–C104 have no measure.
* C47∞ needs twin pairs to be typed outside the known schemas (TT/C80). It also needs a one-hole completeness
  statement (C87 or C73^{2NTF}; the every-TT-side C77 is refuted) and a heterogeneous multi-hole completeness
  statement (MH^A with NN^H).

My guesses, not computed:
* P(C44′ true) ≈ 0.45 (unchanged since R58).
* P(C47∞ true) ≈ 0.4.
* P(either closed within five stages) ≈ 0.02.

**No single statement is a plausible next breakthrough.** The last ten stages made the problem *cleaner*: every
external hypothesis is gone, and what remains is exactly where BEKW's Question 31 puts the difficulty, the
convertibility of head-divergent terms with equal infinitary behaviour. They did not make it *closer*. A refutation of
C44′ (item 3's census could find one) would end route T but would not decide RTA #97 either way.

---

## 5. Kernel names verified (`probes/prototypes/stage569/Check.lean` → `Check.out`, exit 0)

`#check` succeeded for every name below; `#print axioms` gave [propext, Quot.sound] for the nine starred ones.
* **Top termination and Q10:** `R95.q10_iff`\*, `R95.q10_terms`, `R95.q10_head_nn`, `R95.topAcc`\*, `R95.topTermNN`,
  `R95.c91`\*, `R95.c91_witness`, `R95.topTerm_of_oracle`\*, `R95.topTerm_of_markov`, `R95.noInfRootChain`,
  `R95.TopAcc` (printed).
* **Superseded Q10 forms:** `R94.q10_iff_top`, `R94.c91_top`, `R94.q10_head_nn`, `R93Spiral.h14`\*, `Q10.q10_iff`,
  `Q10.q10_iff_nh`, `Q10.st_eng_eq_34`, `C91.c91`, `C91.c91_nh`, `exists_stream`.
* **Conservation and AR:** `ARConserv.conservation`\*, `ARCollapse.ar0`\*, `ARCollapse.c100`, `ARCollapse.ar`\*,
  `ARCollapse.ar_of_em`\* (its EM is a hypothesis, so there is no Classical axiom), `ARCollapse.ar_of_dec`,
  `ARCollapse.ar0_of_conservation`, `ARCell.cellSxy`, `R91AE.collapse`, `R91C.c101`, `R91C.cy_iff_tower`.
* **H-acceptance and twin routes:** `C45.joinable_of_Hacc`, `C45.certified_iff_Hacc`,
  `TwinPP.not_joinable_of_pairOK`, `TwinPStar.theoremAStar`, `TwinPStar.lemmaPStar`,
  `TwinPStar.not_joinable_of_oneOK`, `TwinPStar.c74_P1234`, `TwinPropN.notJoin_of_N`, `TwinPropN.corN1`,
  `TwinPropN.propL`, `TwinPropN.lemmaT`, `TwinLemmaB.tf_of_h1`, `TwinLemmaB.corB1_nest`, `NotC82.theta_family`,
  `TwinTT.tt_theta`, `TwinClaimP.c77At_of_TT`, `TwinH2Theta.sep_all`.
* **Separation schema and decision pieces:** `C92.no_Tinf`, `HnfAut.not_joinable_of_st_ne`, `HnfAut.noHnf_of_st`,
  `HnfSep.not_joinable_of_outer_st34`, `HnfSep.not_joinable_hnf_args`, `not_joinable_hnf_arity`,
  `conv_iff_joinable`, `stepsDecidable`, `AddressAC.decidable_of_AC`, `AddressAC.address_lift`,
  `SpineBottom.c30_exposed`.
* **Definitions:** `TwinKappa.Free.R56Reducible`, `Certified`.

Elaborated examples:
* `exists_stream O (R95.topTerm_of_oracle O) hK hE` (the item fact modulo HnfOracle only);
* `example : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) := R95.q10_iff`.

Not library names (prototypes or outside the library, cited as such):
* `R92B.transfer_steps` (Stage 565 prototype);
* `oracle_nonempty` (`probes/lean_checks/OracleNonempty.lean`).

## 6. Suggested ledger (notes §162), process, cleanliness

**Ledger**:
* **C107 (Lemma RD)** [sketch, R96, not reviewed; registered as a conjecture]: H-rejection is preserved under
  refinement of holes by twin-decomposition contexts. With it, C47∞(irr) gives an r.e. sound witness family.
* **C47∞** is a name for C47 ∧ MH over every arity-1 twin pair, not a new conjecture id.
* All other statuses are as in §2.2. Next ids: C108, notes §163.
* No joinable pair. **RTA #97 open.**

**Process**: one Lean job (`Check.lean`, run twice after a namespace fix, `TwinKappa.Free.R56Reducible`), under
`memguard.sh 12000 timeout 600`, foreground, 2.1 s, 0.60 GB. No Python and no wait loops.

**Cleanliness**:
* There are no commits and no tracked-file edits.
* The untracked additions are this file and `probes/prototypes/stage569/{Check.lean, Check.out}`.
* No library file was touched, no subagents were used and nothing is left running.
