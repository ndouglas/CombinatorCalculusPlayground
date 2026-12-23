import CombinatorCalculusPlayground.Universality.MixedTwinSS

/-!
# Stage 595 (R122): C129K — S-exposure, the bare reduction, and the normal bare class

Promoted from the Stage 594 (R121) Lean prototype `R121Bare.lean` (reviewed once, 1 B / 1 m / 5 n / 3 nits; the
blocker concerned only a paper implication, not the Lean results) together with the reviewer's state-10 example
(`RevBadState`). Imports only `Universality.MixedTwinSS` (hence `MixedTwin`); no existing module is edited. Axioms ⊆
[propext, Quot.sound].

* **σ-free exposure** (`sxB`, `sx_route`, `not_joinable_of_sx`): if some S-reduct `D` of a context `C` has a label
  leaf `c j` reachable from the root through `S u` / `S u v` nodes only (tokens `sc` / `s1` / `s2`), then for ANY two
  filler maps that are FreeTwin on the occurring labels the fillings of `C` are not joinable. No H, class,
  label-count or SS hypothesis (SS pairs are allowed, so this is stronger than `Labs`); the address is persistent by
  SpineBottom's hnf rule (`extractH_fill` + `not_joinable_of_extract`); `FreeTwin.ne` excludes equal sides at the
  exposed label.
* **Final hit at the spine leaf** (`sxF`, `not_joinable_of_sxF`): the same with the route ending at a subterm whose
  right-spine leaf is a label `c j`, given rh-SUF of the pair at `j` (kernel `certOKH` route with any β); in
  particular (`not_joinable_of_spineC`) every context whose right-spine leaf is a label. Under `JoinRhSuf.C121`
  (⟸ `RightPath.C122`) rh-SUF holds for every FreeTwin pair (`not_joinable_of_sxF_C121`); for NfTwin1 pairs and for
  Q1 / P1 it is a kernel theorem, so C121 is needed only for final hits on general FreeTwin pairs.
* **The bare reduction** (`splitAux`, `c120mixedK_of_bare`, `iff_bare`): every applied occurrence can be split off
  into a fresh label with the same pair (fillings literally equal, H label-blind; `Labs` is per label, so repeated
  pairs are allowed), which is then only applied and is eliminated by `MixedTwin.elim_step`; eliminations keep every
  remaining occurrence bare. Hence **`C120same ∧ C129K ↔ C120same ∧ C129Kbare`**, where `C129Kbare` is C129K
  restricted to contexts in which **every label occurrence is unapplied** (`allBare`); with the kernel's SS discharge
  `c120mixedK_iff_bare : C120mixedK ↔ C120same ∧ C129Kbare` and `c120mixedAll_iff_bare`. `C129Kbare` is a `Prop`
  definition (an open statement), used only as an explicit hypothesis or an iff side.
* **Normal bare contexts** (`bare_normal_sx`, `c129Kbare_normal`, `c129Kbare_on_normal`): a GT-normal all-bare
  context with an occurring label is σ-free exposed, so C129Kbare holds on every context with a normal reduct that
  is all-bare, in particular on every normal one (no H hypothesis).
* **Correction of `MixedTwin.C129K`'s docstring** (registered, not edited there): its "on normal class-B contexts
  it is easy" is wrong for contexts with an applied label occurrence. Witness `Cn = y₀ y₁ y₀` (normal, class B,
  H-rejected, not all-bare): its Q1 / P1 fillings are NOT normal (`Cn_fill_not_normal`), and their separation
  (`Cn_sep`) needs rh-SUF of Q1 (`JoinRhSuf.q1_rhSuf`). C129K on normal non-bare class-B contexts is **not** proved
  directly here; such contexts go through split + elimination into C129Kbare on derived contexts. What is proved
  on the normal side is C129Kbare (all-bare contexts).
* Witnesses: `Cn`; `Cx` (non-normal, all-bare, class B, H-rejected, separated by `sxB` on its normal reduct `Dx`);
  `Cs` (a split example). **State-10 example** (reviewer, `bad10_*`): `sss_lift` (`S (S S) □` lifts FreeTwin pairs),
  so `(S (S S) Q1₁, S (S S) Q1₂)` is a non-SS FreeTwin pair, i.e. admitted by `Labs`, with both sides in BEKW state
  10 ∉ `TwinElim.goodStates`: `Labs` does not confine filler states to the good states.

K-free throughout; no classical case split.
-/

set_option autoImplicit false

open Term

namespace MixedTwinBare

open C45 (GT)
open TwinElim (TwinLaw appliedGE appAux occursC)
open TwinRouteH (fillH extractH ClsH spineC)
open TwinEQ (FreeTwin IsSS mT)
open SpineBottom (Tok)
open MixedTwin (Labs lsub gOf nc C120same C120mixedK C129K)

-- ## 0. Occurrences go backwards along reduction

theorem occursC_of_step {i : Nat} {t u : GT Nat} (h : C45.GT.Step t u) (hu : occursC i u = true) :
    occursC i t = true := by
  induction h with
  | S_red a b c =>
    simp only [occursC, Bool.or_eq_true, Bool.false_or] at hu ⊢
    rcases hu with (h | h) | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | appL _ ih =>
    simp only [occursC, Bool.or_eq_true] at hu ⊢
    rcases hu with h | h
    · exact Or.inl (ih h)
    · exact Or.inr h
  | appR _ ih =>
    simp only [occursC, Bool.or_eq_true] at hu ⊢
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

theorem occursC_of_steps {i : Nat} {t u : GT Nat} (h : C45.GT.Steps t u) (hu : occursC i u = true) :
    occursC i t = true := by
  induction h with
  | refl => exact hu
  | tail s _ ih => exact occursC_of_step s (ih hu)

theorem occursC_spineC : ∀ {t : GT Nat} {j : Nat}, spineC t = some j → occursC j t = true
  | .S, _, h => by simp [spineC] at h
  | .c k, _, h => by
    simp only [spineC, Option.some.injEq] at h; subst h; simp [occursC]
  | .app _ x, _, h => by
    simp only [spineC] at h
    simp only [occursC, occursC_spineC h, Bool.or_true]

-- ## 1. Filler maps normalised off the occurring labels

/-- `τ` on the labels occurring in `C`, `S` elsewhere (fillings unchanged, `fillH_congr`). -/
def tr (C : GT Nat) (τ : Nat → Term) : Nat → Term := fun i => if occursC i C = true then τ i else S

theorem fillH_tr (C : GT Nat) (τ : Nat → Term) : fillH (tr C τ) C = fillH τ C :=
  TwinElim.fillH_congr C fun i hi => by simp [tr, hi]

theorem tr_occ {C : GT Nat} {τ : Nat → Term} {i : Nat} (h : occursC i C = true) : tr C τ i = τ i := by
  simp [tr, h]

/-- both normalised maps lie in one class `ClsH σ` (σ the common BEKW state), for FreeTwin pairs on the labels. -/
theorem cls_tr {C : GT Nat} {τ τ' : Nat → Term} (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)) :
    ClsH (fun i => HnfAut.st (tr C τ i)) (tr C τ) ∧ ClsH (fun i => HnfAut.st (tr C τ i)) (tr C τ') := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases h : occursC i C = true
    · have ft := hL i h
      simp only [tr, h, if_true]
      exact ⟨ft.twinPair.k₁, SpineHole.anchored_of_normal ft.twinPair.k₁ ft.n₁, rfl⟩
    · simp only [tr, h]
      exact ⟨KFree.S, rfl, rfl⟩
  · by_cases h : occursC i C = true
    · have ft := hL i h
      simp only [tr, h, if_true]
      exact ⟨ft.twinPair.k₂, SpineHole.anchored_of_normal ft.twinPair.k₂ ft.n₂, ft.st_eq.symm⟩
    · simp only [tr, h]
      exact ⟨KFree.S, rfl, rfl⟩

theorem kfree_tr {C : GT Nat} {τ τ' : Nat → Term} (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)) :
    (∀ i, KFree (tr C τ i)) ∧ ∀ i, KFree (tr C τ' i) :=
  ⟨fun i => (cls_tr hL).1 i |>.kf, fun i => (cls_tr hL).2 i |>.kf⟩

-- ## 2. σ-free exposure of a label leaf

/-- **σ-free exposure**: a label leaf reachable from the root through `S u` (→ u) and `S u v` (→ u or v) nodes. -/
def sxB : GT Nat → Bool
  | .c _ => true
  | .app .S x => sxB x
  | .app (.app .S a) b => sxB a || sxB b
  | _ => false

/-- an `sxB` term carries a token route (tokens `sc`, `s1`, `s2`, read in EVERY heterogeneous reading) to a label leaf. -/
theorem sx_route : ∀ D : GT Nat, sxB D = true →
    ∃ (β : List Tok) (j : Nat), occursC j D = true ∧ ∀ σ : Nat → Nat, extractH σ β D = some (.c j)
  | .c j, _ => ⟨[], j, by simp [occursC], fun _ => rfl⟩
  | .S, h => by simp [sxB] at h
  | .app .S x, h => by
    obtain ⟨β, j, ho, he⟩ := sx_route x h
    refine ⟨.sc :: β, j, by simp only [occursC, ho, Bool.or_true], fun σ => ?_⟩
    simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokScH]
    exact he σ
  | .app (.c _) _, h => by simp [sxB] at h
  | .app (.app .S a) b, h => by
    simp only [sxB, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨β, j, ho, he⟩ := sx_route a h
      refine ⟨.s1 :: β, j, by simp only [occursC, ho, Bool.or_true, Bool.true_or], fun σ => ?_⟩
      simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokS1H]
      exact he σ
    · obtain ⟨β, j, ho, he⟩ := sx_route b h
      refine ⟨.s2 :: β, j, by simp only [occursC, ho, Bool.or_true], fun σ => ?_⟩
      simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokS2H]
      exact he σ
  | .app (.app (.c _) _) _, h => by simp [sxB] at h
  | .app (.app (.app _ _) _) _, h => by simp [sxB] at h

/-- **σ-free exposure separates**: a reduct with an exposed label leaf ⇒ the fillings by any two
filler maps that are FreeTwin on the occurring labels are not joinable (any number of labels, no H hypothesis). -/
theorem not_joinable_of_sx {C D : GT Nat} (hs : C45.GT.Steps C D) (hx : sxB D = true) {τ τ' : Nat → Term}
    (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)) : ¬ Joinable (fillH τ C) (fillH τ' C) := by
  obtain ⟨β, j, hj, he⟩ := sx_route D hx
  have hjC := occursC_of_steps hs hj
  obtain ⟨c₁, c₂⟩ := cls_tr hL
  obtain ⟨k₁, k₂⟩ := kfree_tr hL
  have e₁ := TwinRouteH.extractH_fill c₁ β (he _)
  have e₂ := TwinRouteH.extractH_fill c₂ β (he _)
  simp only [fillH, tr_occ hjC] at e₁ e₂
  rw [← fillH_tr C τ, ← fillH_tr C τ']
  exact SpineBottom.not_joinable_of_extract (TwinRouteH.kfree_fillH k₁ C) (TwinRouteH.kfree_fillH k₂ C)
    (TwinRouteH.fillH_steps hs) (TwinRouteH.fillH_steps hs) e₁ e₂ (hL j hjC).n₁ (hL j hjC).n₂ (hL j hjC).ne

-- ## 3. σ-free final hit (a label at the bottom of the right spine of the route's result)

/-- **σ-free final-hit exposure**: an `sxB`-style route ending at a subterm whose right-spine leaf is a label. -/
def sxF : GT Nat → Bool
  | .c _ => true
  | .app .S x => sxF x
  | .app (.app .S a) b => sxF a || sxF b
  | t => (spineC t).isSome

theorem sxF_route : ∀ D : GT Nat, sxF D = true →
    ∃ (β : List Tok) (E : GT Nat) (j : Nat), spineC E = some j ∧ occursC j D = true ∧
      ∀ σ : Nat → Nat, extractH σ β D = some E
  | .c j, _ => ⟨[], .c j, j, rfl, by simp [occursC], fun _ => rfl⟩
  | .S, h => by simp [sxF, spineC] at h
  | .app .S x, h => by
    obtain ⟨β, E, j, hE, ho, he⟩ := sxF_route x h
    refine ⟨.sc :: β, E, j, hE, by simp only [occursC, ho, Bool.or_true], fun σ => ?_⟩
    simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokScH]
    exact he σ
  | .app (.c k) x, h => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (by simpa [sxF] using h)
    exact ⟨[], _, j, hj, occursC_spineC hj, fun _ => rfl⟩
  | .app (.app .S a) b, h => by
    simp only [sxF, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨β, E, j, hE, ho, he⟩ := sxF_route a h
      refine ⟨.s1 :: β, E, j, hE, by simp only [occursC, ho, Bool.or_true, Bool.true_or], fun σ => ?_⟩
      simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokS1H]
      exact he σ
    · obtain ⟨β, E, j, hE, ho, he⟩ := sxF_route b h
      refine ⟨.s2 :: β, E, j, hE, by simp only [occursC, ho, Bool.or_true], fun σ => ?_⟩
      simp only [extractH, TwinRouteH.tokH, TwinRouteH.tokS2H]
      exact he σ
  | .app (.app (.c k) a) b, h => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (by simpa [sxF] using h)
    exact ⟨[], _, j, hj, occursC_spineC hj, fun _ => rfl⟩
  | .app (.app (.app f g) a) b, h => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (by simpa [sxF] using h)
    exact ⟨[], _, j, hj, occursC_spineC hj, fun _ => rfl⟩

/-- **σ-free final hit separates**: a reduct with an `sxF` route ⇒ not joinable, for filler maps
FreeTwin on the occurring labels and rh-SUF on them. -/
theorem not_joinable_of_sxF {C D : GT Nat} (hs : C45.GT.Steps C D) (hx : sxF D = true) {τ τ' : Nat → Term}
    (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i))
    (hsuf : ∀ i, occursC i C = true → TwinFinalHit.RhSuf (τ i) (τ' i)) :
    ¬ Joinable (fillH τ C) (fillH τ' C) := by
  obtain ⟨β, E, j, hE, hj, he⟩ := sxF_route D hx
  have hjC := occursC_of_steps hs hj
  obtain ⟨c₁, c₂⟩ := cls_tr hL
  have hX : TwinRouteH.XEFH0H (fun i => HnfAut.st (tr C τ i)) j C :=
    ⟨D, E, β, hs, hE, fun τ₀ c => TwinRouteH.extractH_fill c β (he _)⟩
  have h := TwinRouteH.not_joinable_of_XEFH0H c₁ c₂ (by rw [tr_occ hjC]; exact (hL j hjC).n₁)
    (by rw [tr_occ hjC]; exact (hL j hjC).n₂) (by rw [tr_occ hjC, tr_occ hjC]; exact hsuf j hjC) hX
  rwa [fillH_tr, fillH_tr] at h

/-- in particular: a context whose right-spine leaf is a label (rh-SUF at that label). -/
theorem not_joinable_of_spineC {C : GT Nat} {j : Nat} (hj : spineC C = some j) {τ τ' : Nat → Term}
    (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)) (hsuf : TwinFinalHit.RhSuf (τ j) (τ' j)) :
    ¬ Joinable (fillH τ C) (fillH τ' C) := by
  obtain ⟨c₁, c₂⟩ := cls_tr hL
  have hjC := occursC_spineC hj
  have hX : TwinRouteH.XEFH0H (fun i => HnfAut.st (tr C τ i)) j C :=
    ⟨C, C, [], .refl _, hj, fun τ₀ _ => rfl⟩
  have h := TwinRouteH.not_joinable_of_XEFH0H c₁ c₂ (by rw [tr_occ hjC]; exact (hL j hjC).n₁)
    (by rw [tr_occ hjC]; exact (hL j hjC).n₂) (by rw [tr_occ hjC, tr_occ hjC]; exact hsuf) hX
  rwa [fillH_tr, fillH_tr] at h

/-- under C121 (⟸ C122, `RightPath.c121_of_c122`) every FreeTwin pair is rh-SUF. -/
theorem not_joinable_of_sxF_C121 (hc : JoinRhSuf.C121) {C D : GT Nat} (hs : C45.GT.Steps C D) (hx : sxF D = true)
    {τ τ' : Nat → Term} (hL : ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)) :
    ¬ Joinable (fillH τ C) (fillH τ' C) :=
  not_joinable_of_sxF hs hx hL fun i hi => JoinRhSuf.rhSuf_of_C121 hc (hL i hi)

-- ## 4. Bare contexts and the bare reduction

/-- every constant occurrence heads a spine with no argument (`n` arguments collected). -/
def bareAux : Nat → GT Nat → Bool
  | _, .S => true
  | n, .c _ => n == 0
  | n, .app f x => bareAux (n + 1) f && bareAux 0 x

/-- **all-bare**: no label occurrence of `C` is applied. -/
def allBare (C : GT Nat) : Bool := bareAux 0 C

/-- every occurrence of `c j` heads a spine with no argument. -/
def bareI (j : Nat) : Nat → GT Nat → Bool
  | _, .S => true
  | n, .c i => if i = j then n == 0 else true
  | n, .app f x => bareI j (n + 1) f && bareI j 0 x

/-- **pure**: every occurring label is only applied or only bare in `C`. -/
def PureL (C : GT Nat) : Prop := ∀ i, occursC i C = true → appliedGE i 1 C = true ∨ bareI i 0 C = true

/-- **C129Kbare** [the statement; open]: C129K restricted to all-bare contexts. -/
def C129Kbare : Prop :=
  ∀ (C : GT Nat) (τ τ' : Nat → Term), Labs τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false →
    allBare C = true →
    (∃ a b, a ≠ b ∧ occursC a C = true ∧ occursC b C = true) →
    (∀ i, occursC i C = true → ∀ C', C45.GT.Steps C C' → appliedGE i 1 C' = false) →
    ¬ Joinable (fillH τ C) (fillH τ' C)

theorem bareAux_app {n : Nat} {f x : GT Nat} (h : bareAux n (.app f x) = true) :
    bareAux (n + 1) f = true ∧ bareAux 0 x = true := by
  simpa only [bareAux, Bool.and_eq_true] using h

theorem appAux_gOf (i k : Nat) : ∀ (q : Term) (n : Nat), appAux i k n (gOf q) = true
  | .S, _ => rfl
  | .K, _ => rfl
  | .app f x, n => by simp only [gOf, appAux, appAux_gOf i k f, appAux_gOf i k x, Bool.and_self]

theorem bareI_gOf (i : Nat) : ∀ (q : Term) (n : Nat), bareI i n (gOf q) = true
  | .S, _ => rfl
  | .K, _ => rfl
  | .app f x, n => by simp only [gOf, bareI, bareI_gOf i f, bareI_gOf i x, Bool.and_self]

theorem appAux_lsub {i j : Nat} (hij : i ≠ j) (q : Term) :
    ∀ (C : GT Nat) (n : Nat), appAux i 1 n (lsub j (gOf q) C) = appAux i 1 n C
  | .S, _ => rfl
  | .c k, n => by
    by_cases hk : k = j
    · subst hk
      have : ¬ k = i := fun h => hij h.symm
      simp [lsub, appAux_gOf, appAux, this]
    · simp [lsub, hk]
  | .app f x, n => by simp only [lsub, appAux, appAux_lsub hij q f, appAux_lsub hij q x]

theorem bareI_lsub {i j : Nat} (hij : i ≠ j) (q : Term) :
    ∀ (C : GT Nat) (n : Nat), bareI i n (lsub j (gOf q) C) = bareI i n C
  | .S, _ => rfl
  | .c k, n => by
    by_cases hk : k = j
    · subst hk
      have : ¬ k = i := fun h => hij h.symm
      simp [lsub, bareI_gOf, bareI, this]
    · simp [lsub, hk]
  | .app f x, n => by simp only [lsub, bareI, bareI_lsub hij q f, bareI_lsub hij q x]

/-- eliminating a label keeps the other labels pure. -/
theorem pure_lsub {C : GT Nat} (hP : PureL C) (j : Nat) (q : Term) : PureL (lsub j (gOf q) C) := by
  intro i hi
  obtain ⟨hiC, hij⟩ := MixedTwin.occursC_sub i j q C hi
  unfold appliedGE
  rw [appAux_lsub hij q C 0, bareI_lsub hij q C 0]
  exact hP i hiC

theorem bareAux_of_bareI : ∀ (C : GT Nat) (n : Nat), (∀ i, occursC i C = true → bareI i n C = true) →
    bareAux n C = true
  | .S, _, _ => rfl
  | .c k, n, h => by
    have := h k (by simp [occursC])
    simpa [bareI, bareAux] using this
  | .app f x, n, h => by
    have hf := bareAux_of_bareI f (n + 1) fun i hi => by
      have := h i (by simp only [occursC, hi, Bool.true_or])
      simp only [bareI, Bool.and_eq_true] at this
      exact this.1
    have hx := bareAux_of_bareI x 0 fun i hi => by
      have := h i (by simp only [occursC, hi, Bool.or_true])
      simp only [bareI, Bool.and_eq_true] at this
      exact this.2
    simp only [bareAux, hf, hx, Bool.and_self]

/-- a pure context in which no label is only applied is all-bare. -/
theorem allBare_of_pure {C : GT Nat} (hP : PureL C) (h : ∀ i, occursC i C = true → appliedGE i 1 C = false) :
    allBare C = true :=
  bareAux_of_bareI C 0 fun i hi => by
    rcases hP i hi with a | b
    · rw [h i hi] at a; cases a
    · exact b

/-- the induction (`MixedTwin.reduce_aux` on pure contexts; terminal class B is all-bare). -/
theorem pure_aux (hsame : C120same) (hb : C129Kbare) :
    ∀ (n : Nat) (C : GT Nat), nc C < n → PureL C → ∀ τ τ' : Nat → Term, Labs τ τ' C →
      CertAut.Hacc (TwinEQ.toCtx C) = false → ¬ Joinable (fillH τ C) (fillH τ' C) := by
  intro n
  induction n with
  | zero => intro C hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro C hn hP τ τ' hL hrej hj
    have caseA : (∃ j, occursC j C = true ∧ ∃ C', C45.GT.Steps C C' ∧ appliedGE j 1 C' = true) → False := by
      rintro ⟨j, hocc, C', hs, happ⟩
      obtain ⟨q, -, -, hJ, hH, hL', -, hlt⟩ := MixedTwin.elim_step hs happ hocc hL
      exact ih _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) (pure_lsub hP j q) τ τ' hL' (hH.trans hrej)
        (hJ.1 hj)
    have hB : ∀ i, occursC i C = true → ∀ C', C45.GT.Steps C C' → appliedGE i 1 C' = false := by
      intro i hi C' hs
      cases h : appliedGE i 1 C'
      · rfl
      · exact (caseA ⟨i, hi, C', hs, h⟩).elim
    have hbare : allBare C = true := allBare_of_pure hP fun i hi => hB i hi C (.refl _)
    have caseB2 : (∃ a b, a ≠ b ∧ occursC a C = true ∧ occursC b C = true) → False := fun h2 =>
      hb C τ τ' hL hrej hbare h2 hB hj
    have caseB1 : (∃ i₀, occursC i₀ C = true) → False := by
      rintro ⟨i₀, h₀⟩
      have hone : ∀ i, occursC i C = true → i = i₀ := fun i hi =>
        if hii : i = i₀ then hii else (caseB2 ⟨i, i₀, hii, hi, h₀⟩).elim
      obtain ⟨ft, hSS⟩ := hL i₀ h₀
      rw [MixedTwin.fillH_one C hone, MixedTwin.fillH_one C hone] at hj
      exact hsame _ _ _ ft hSS hrej hj
    have h0 : ∀ i, occursC i C = false := fun i => by
      cases h : occursC i C
      · rfl
      · exact (caseB1 ⟨i, h⟩).elim
    rw [MixedTwin.hacc_closed h0] at hrej
    cases hrej

-- ### splitting applied occurrences into fresh labels

/-- a strict upper bound of the labels. -/
def bnd : GT Nat → Nat
  | .S => 0
  | .c i => i + 1
  | .app f x => max (bnd f) (bnd x)

theorem lt_bnd : ∀ {C : GT Nat} {i : Nat}, occursC i C = true → i < bnd C
  | .S, _, h => by cases h
  | .c k, i, h => by
    have : k = i := by simpa [occursC] using h
    subst this; simp [bnd]
  | .app f x, i, h => by
    simp only [occursC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Nat.lt_of_lt_of_le (lt_bnd h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_bnd h) (Nat.le_max_right _ _)

/-- applied occurrences `c i` become `c (N + i)`; bare ones stay. -/
def splitAux (N : Nat) : Nat → GT Nat → GT Nat
  | _, .S => .S
  | n, .c i => if n = 0 then .c i else .c (N + i)
  | n, .app f x => .app (splitAux N (n + 1) f) (splitAux N 0 x)

/-- the original label of a split label. -/
def lab (N k : Nat) : Nat := if N ≤ k then k - N else k

theorem fillH_split {N : Nat} {τ : Nat → Term} :
    ∀ (C : GT Nat) (n : Nat), (∀ i, occursC i C = true → i < N) →
      fillH (fun k => τ (lab N k)) (splitAux N n C) = fillH τ C
  | .S, _, _ => rfl
  | .c i, n, h => by
    have hi : i < N := h i (by simp [occursC])
    by_cases hn : n = 0
    · simp only [splitAux, hn, if_true, fillH, lab]
      rw [if_neg (by omega)]
    · simp only [splitAux, hn, if_false, fillH, lab]
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  | .app f x, n, h => by
    simp only [splitAux, fillH]
    rw [fillH_split f (n + 1) fun i hi => h i (by simp only [occursC, hi, Bool.true_or]),
      fillH_split x 0 fun i hi => h i (by simp only [occursC, hi, Bool.or_true])]

theorem occursC_split {N : Nat} :
    ∀ (C : GT Nat) (n k : Nat), (∀ i, occursC i C = true → i < N) →
      occursC k (splitAux N n C) = true → occursC (lab N k) C = true
  | .S, _, _, _, h => by cases h
  | .c i, n, k, hN, h => by
    have hi : i < N := hN i (by simp [occursC])
    by_cases hn : n = 0
    · simp only [splitAux, hn, if_true, occursC, decide_eq_true_eq] at h
      subst h
      simp [lab, occursC, show ¬ N ≤ i by omega]
    · simp only [splitAux, hn, if_false, occursC, decide_eq_true_eq] at h
      subst h
      simp [lab, occursC]
  | .app f x, n, k, hN, h => by
    simp only [splitAux, occursC, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (occursC_split f (n + 1) k (fun i hi => hN i (by simp only [occursC, hi, Bool.true_or])) h)
    · exact Or.inr (occursC_split x 0 k (fun i hi => hN i (by simp only [occursC, hi, Bool.or_true])) h)

theorem toCtx_split {N : Nat} : ∀ (C : GT Nat) (n : Nat), TwinEQ.toCtx (splitAux N n C) = TwinEQ.toCtx C
  | .S, _ => rfl
  | .c i, n => by by_cases hn : n = 0 <;> simp [splitAux, hn, TwinEQ.toCtx]
  | .app f x, n => by simp only [splitAux, TwinEQ.toCtx, toCtx_split f, toCtx_split x]

theorem split_applied {N k : Nat} (hk : N ≤ k) :
    ∀ (C : GT Nat) (n : Nat), (∀ i, occursC i C = true → i < N) → appAux k 1 n (splitAux N n C) = true
  | .S, _, _ => rfl
  | .c i, n, hN => by
    have hi : i < N := hN i (by simp [occursC])
    by_cases hn : n = 0
    · simp [splitAux, hn, appAux, show ¬ i = k by omega]
    · simp only [splitAux, hn, if_false, appAux]
      split
      · simp; omega
      · rfl
  | .app f x, n, hN => by
    simp only [splitAux, appAux]
    rw [split_applied hk f (n + 1) fun i hi => hN i (by simp only [occursC, hi, Bool.true_or]),
      split_applied hk x 0 fun i hi => hN i (by simp only [occursC, hi, Bool.or_true])]
    rfl

theorem split_bare {N k : Nat} (hk : k < N) :
    ∀ (C : GT Nat) (n : Nat), bareI k n (splitAux N n C) = true
  | .S, _ => rfl
  | .c i, n => by
    by_cases hn : n = 0
    · subst hn
      show bareI k 0 (GT.c i) = true
      simp only [bareI]
      split <;> rfl
    · show bareI k n (if n = 0 then GT.c i else GT.c (N + i)) = true
      rw [if_neg hn]
      simp only [bareI]
      rw [if_neg (by omega)]
  | .app f x, n => by
    simp only [splitAux, bareI, split_bare hk f (n + 1), split_bare hk x 0, Bool.and_self]

theorem pure_split {N : Nat} {C : GT Nat} (hN : ∀ i, occursC i C = true → i < N) : PureL (splitAux N 0 C) := by
  intro k _
  by_cases hk : N ≤ k
  · exact Or.inl (split_applied hk C 0 hN)
  · exact Or.inr (split_bare (by omega) C 0)

/-- **the bare reduction**: C120same ∧ C129Kbare ⇒ C120mixedK. -/
theorem c120mixedK_of_bare (hsame : C120same) (hb : C129Kbare) : C120mixedK := by
  intro C τ τ' hL hrej hj
  have hN : ∀ i, occursC i C = true → i < bnd C := fun i hi => lt_bnd hi
  have hL' : Labs (fun k => τ (lab (bnd C) k)) (fun k => τ' (lab (bnd C) k)) (splitAux (bnd C) 0 C) :=
    fun k hk => hL _ (occursC_split C 0 k hN hk)
  have hrej' : CertAut.Hacc (TwinEQ.toCtx (splitAux (bnd C) 0 C)) = false := by rw [toCtx_split]; exact hrej
  refine pure_aux hsame hb _ _ (Nat.lt_succ_self _) (pure_split hN) _ _ hL' hrej' ?_
  rw [fillH_split C 0 hN, fillH_split C 0 hN]
  exact hj

theorem c129Kbare_of_c129K : C129K → C129Kbare := fun h C τ τ' hL hrej _ h2 hB => h C τ τ' hL hrej h2 hB

/-- **the open core, sharpened**: `C120same ∧ C129K ↔ C120same ∧ C129Kbare`. -/
theorem iff_bare : C120same ∧ C129K ↔ C120same ∧ C129Kbare :=
  ⟨fun ⟨a, b⟩ => ⟨a, c129Kbare_of_c129K b⟩, fun ⟨a, b⟩ => MixedTwin.c120mixedK_iff.1 (c120mixedK_of_bare a b)⟩

theorem c120mixedK_iff_bare : C120mixedK ↔ C120same ∧ C129Kbare := MixedTwin.c120mixedK_iff.trans iff_bare

/-- with the kernel's SS discharge: the mixed-pair C120 over ALL FreeTwin labels. -/
theorem c120mixedAll_iff_bare : MixedTwinSS.C120mixedAll ↔ C120same ∧ C129Kbare :=
  MixedTwinSS.c120mixedAll_iff_same.trans iff_bare

-- ## 5. Normal all-bare contexts are σ-free exposed

theorem bareAux_succ : ∀ (t : GT Nat) (n : Nat), bareAux (n + 1) t = bareAux 1 t
  | .S, _ => rfl
  | .c _, n => by simp [bareAux]
  | .app f x, n => by simp only [bareAux, bareAux_succ f (n + 1), bareAux_succ f 1]

/-- the head of a normal application whose head occurrence is bare-compatible is `S` or `S a`. -/
theorem nf_head : ∀ (f x : GT Nat), TwinKappa.Free.Normal (.app f x) → bareAux 1 f = true →
    f = .S ∨ ∃ a, f = .app .S a
  | .S, _, _, _ => Or.inl rfl
  | .c _, _, _, hb => by simp [bareAux] at hb
  | .app .S a, _, _, _ => Or.inr ⟨a, rfl⟩
  | .app (.c _) _, _, _, hb => by simp [bareAux] at hb
  | .app (.app g b) a, x, hn, hb => by
    exfalso
    have hb' : bareAux 1 (.app g b) = true := by
      rw [← bareAux_succ _ 1]; exact (bareAux_app hb).1
    have hn' : TwinKappa.Free.Normal (.app (.app g b) a) := fun u hu => hn _ (.appL hu)
    rcases nf_head (.app g b) a hn' hb' with h | ⟨e, h⟩
    · cases h
    · cases h
      exact hn _ (.S_red _ _ _)

/-- **normal all-bare ⇒ σ-free exposed**. -/
theorem bare_normal_sx : ∀ C : GT Nat, allBare C = true → TwinKappa.Free.Normal C →
    (∃ i, occursC i C = true) → sxB C = true
  | .c _, _, _, _ => rfl
  | .S, _, _, ⟨i, hi⟩ => by simp [occursC] at hi
  | .app .S x, hb, hn, ⟨i, hi⟩ => by
    show sxB x = true
    exact bare_normal_sx x (bareAux_app hb).2 (fun u hu => hn _ (.appR hu)) ⟨i, by simpa [occursC] using hi⟩
  | .app (.c _) _, hb, _, _ => by simp [allBare, bareAux] at hb
  | .app (.app .S a) b, hb, hn, ⟨i, hi⟩ => by
    have h1 := bareAux_app hb
    have ha : bareAux 0 a = true := (bareAux_app h1.1).2
    simp only [sxB, Bool.or_eq_true]
    simp only [occursC, Bool.false_or, Bool.or_eq_true] at hi
    rcases hi with h | h
    · exact Or.inl (bare_normal_sx a ha (fun u hu => hn _ (.appL (.appR hu))) ⟨i, h⟩)
    · exact Or.inr (bare_normal_sx b h1.2 (fun u hu => hn _ (.appR hu)) ⟨i, h⟩)
  | .app (.app (.c _) _) _, hb, _, _ => by simp [allBare, bareAux] at hb
  | .app (.app (.app g e) a) x, hb, hn, _ => by
    exfalso
    rcases nf_head _ x hn (bareAux_app hb).1 with h | ⟨e', h⟩
    · cases h
    · cases h

/-- **C129Kbare on contexts with a normal all-bare reduct**; in particular on every normal
all-bare context (no H, class-B or label-count hypothesis needed). -/
theorem c129Kbare_normal {C D : GT Nat} (hs : C45.GT.Steps C D) (hb : allBare D = true)
    (hn : TwinKappa.Free.Normal D) (hocc : ∃ i, occursC i D = true) {τ τ' : Nat → Term} (hL : Labs τ τ' C) :
    ¬ Joinable (fillH τ C) (fillH τ' C) :=
  not_joinable_of_sx hs (bare_normal_sx D hb hn hocc) fun i hi => (hL i hi).1

/-- C129Kbare holds on the normal contexts (a sub-statement of the open `C129Kbare`). -/
theorem c129Kbare_on_normal : ∀ (C : GT Nat) (τ τ' : Nat → Term), Labs τ τ' C → allBare C = true →
    TwinKappa.Free.Normal C → (∃ a b, a ≠ b ∧ occursC a C = true ∧ occursC b C = true) →
    ¬ Joinable (fillH τ C) (fillH τ' C) :=
  fun C _ _ hL hb hn ⟨a, _, _, ha, _⟩ => c129Kbare_normal (.refl C) hb hn ⟨a, ha⟩ hL

-- ## 6. Witnesses

section W

open MixedTwin (τL τR q1a q1b lab0 lab1)

local notation "y0" => (GT.c 0 : GT Nat)
local notation "y1" => (GT.c 1 : GT Nat)
local notation "s" => (GT.S : GT Nat)
local infixl:100 " ⬝ " => GT.app

theorem occ01 {C : GT Nat} (h : ∀ i, occursC i C = true → i = 0 ∨ i = 1) : Labs τL τR C := fun i hi => by
  rcases h i hi with rfl | rfl
  · exact lab0
  · exact lab1

/-- `y₀ y₁ y₀`: normal, H-rejected, class B, NOT all-bare. -/
def Cn : GT Nat := y0 ⬝ y1 ⬝ y0

theorem Cn_normal : TwinKappa.Free.Normal Cn :=
  TwinKappa.Free.nf_app_of_hd (TwinKappa.Free.nf_cA (TwinKappa.Free.nf_c 1)) (TwinKappa.Free.nf_c 0) rfl

theorem occ_Cn {i : Nat} (hi : occursC i Cn = true) : i = 0 ∨ i = 1 := by
  simp only [Cn, occursC, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

/-- **Cn meets every hypothesis of C129K** (Q1 at y₀, P1 at y₁) and is not all-bare. -/
theorem Cn_hyps : Labs τL τR Cn ∧ CertAut.Hacc (TwinEQ.toCtx Cn) = false ∧
    (∃ a b, a ≠ b ∧ occursC a Cn = true ∧ occursC b Cn = true) ∧
    (∀ i, occursC i Cn = true → ∀ C', C45.GT.Steps Cn C' → appliedGE i 1 C' = false) ∧ allBare Cn = false := by
  refine ⟨occ01 fun i hi => occ_Cn hi, by decide +kernel, ⟨0, 1, by decide, by decide, by decide⟩,
    fun i hi C' hs => ?_, by decide⟩
  rw [← Cn_normal.steps_eq hs]
  rcases occ_Cn hi with rfl | rfl <;> decide

/-- **the fillings of the normal class-B context Cn are NOT normal** (correction of the R118 review's "easy part":
on a normal class-B context with an applied occurrence the fillings need not be normal forms). -/
theorem Cn_fill_not_normal : ¬ NormalForm (fillH τL Cn) ∧ ¬ NormalForm (fillH τR Cn) :=
  ⟨fun h => h ⟨_, Step.appL (Step.S_red _ _ _)⟩, fun h => h ⟨_, Step.appL (Step.S_red _ _ _)⟩⟩

/-- … and they are separated by the final hit at the spine leaf y₀ (Q1 is rh-SUF). -/
theorem Cn_sep : ¬ Joinable (fillH τL Cn) (fillH τR Cn) :=
  not_joinable_of_spineC (j := 0) rfl (fun i hi => (Cn_hyps.1 i hi).1) JoinRhSuf.q1_rhSuf

/-- `S S (S y₀) y₁ ⟶ S y₁ (S y₀ y₁)`: non-normal, all-bare, H-rejected, class B. -/
def Cx : GT Nat := s ⬝ s ⬝ (s ⬝ y0) ⬝ y1
def Dx : GT Nat := s ⬝ y1 ⬝ (s ⬝ y0 ⬝ y1)

theorem Cx_Dx : C45.GT.Step Cx Dx := .S_red _ _ _

theorem Dx_normal : TwinKappa.Free.Normal Dx :=
  TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_c 1) (TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_c 0) (TwinKappa.Free.nf_c 1))

theorem Cx_step {u : GT Nat} (h : C45.GT.Step Cx u) : u = Dx := by
  unfold Cx at h
  cases h with
  | S_red => rfl
  | appL h =>
    cases h with
    | appL h =>
      cases h with
      | appL h => cases h
      | appR h => cases h
    | appR h =>
      cases h with
      | appL h => cases h
      | appR h => cases h
  | appR h => cases h

theorem Cx_steps {D : GT Nat} (h : C45.GT.Steps Cx D) : D = Cx ∨ D = Dx := by
  cases h with
  | refl => exact Or.inl rfl
  | tail st r =>
    rw [Cx_step st] at r
    exact Or.inr (Dx_normal.steps_eq r).symm

theorem occ_Cx {i : Nat} (hi : occursC i Cx = true) : i = 0 ∨ i = 1 := by
  simp only [Cx, occursC, Bool.or_eq_true, Bool.false_or, decide_eq_true_eq] at hi
  omega

/-- **Cx meets every hypothesis of C129Kbare** and is not normal. -/
theorem Cx_hyps : Labs τL τR Cx ∧ CertAut.Hacc (TwinEQ.toCtx Cx) = false ∧ allBare Cx = true ∧
    (∃ a b, a ≠ b ∧ occursC a Cx = true ∧ occursC b Cx = true) ∧
    (∀ i, occursC i Cx = true → ∀ C', C45.GT.Steps Cx C' → appliedGE i 1 C' = false) ∧
    ¬ TwinKappa.Free.Normal Cx := by
  refine ⟨occ01 fun i hi => occ_Cx hi, by decide +kernel, by decide, ⟨0, 1, by decide, by decide, by decide⟩,
    fun i hi C' hs => ?_, fun h => h _ Cx_Dx⟩
  rcases Cx_steps hs with rfl | rfl <;> rcases occ_Cx hi with rfl | rfl <;> decide

/-- **C129Kbare at Cx** by σ-free exposure on the normal reduct Dx (the same for every Labs filling). -/
theorem Cx_sep : ¬ Joinable (fillH τL Cx) (fillH τR Cx) :=
  c129Kbare_normal (.single Cx_Dx) (by decide) Dx_normal ⟨0, by decide⟩ Cx_hyps.1

/-- the split of `y₀ (y₀ y₀ y₁ (y₀ S))` (no token route at any σ, census `Hnone`): its applied occurrences become the
fresh label 2; the result is pure, so the bare reduction leaves only all-bare terminal contexts. -/
def Cs : GT Nat := y0 ⬝ (y0 ⬝ y0 ⬝ y1 ⬝ (y0 ⬝ s))

theorem Cs_split : splitAux (bnd Cs) 0 Cs = GT.c 2 ⬝ (GT.c 2 ⬝ y0 ⬝ y1 ⬝ (GT.c 2 ⬝ s)) ∧
    CertAut.Hacc (TwinEQ.toCtx Cs) = false ∧ allBare Cs = false := by
  refine ⟨by decide, by decide +kernel, by decide⟩

end W

-- ## 7. The state-10 example (reviewer): `Labs` does not confine filler states

/-- **the `S (S S) □` lift** (reviewer): `S (S S) x c ⟶ S S c (x c) ⟶ S (x c) (c (x c)) ⟶* S w (c w)`. -/
theorem sss_lift {b b' : Term} (ft : FreeTwin b b') :
    FreeTwin (app (app S (app S S)) b) (app (app S (app S S)) b') := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  refine ⟨TwinFamilies.nf_SAB (TwinFamilies.nf_SA TwinFamilies.nf_S) ft.n₁,
    TwinFamilies.nf_SAB (TwinFamilies.nf_SA TwinFamilies.nf_S) ft.n₂,
    fun e => ft.ne (Term.app.inj e).2, GT.app (GT.app GT.S (GT.app GT.S GT.S)) x₁,
    GT.app (GT.app GT.S (GT.app GT.S GT.S)) x₂, ?_, ?_, GT.app (GT.app GT.S w) (GT.app (GT.c 1) w), ?_, ?_⟩
  · simp [TwinKappa.emb, h₁]
  · simp [TwinKappa.emb, h₂]
  · exact .tail (.S_red _ _ _) (.tail (.S_red _ _ _)
      ((C45.GT.Steps.congL (C45.GT.Steps.congR s₁)).trans (C45.GT.Steps.congR (C45.GT.Steps.congR s₁))))
  · exact .tail (.S_red _ _ _) (.tail (.S_red _ _ _)
      ((C45.GT.Steps.congL (C45.GT.Steps.congR s₂)).trans (C45.GT.Steps.congR (C45.GT.Steps.congR s₂))))

/-- `(S (S S) Q1₁, S (S S) Q1₂)` is FreeTwin. -/
theorem bad10_ft : FreeTwin (app (app S (app S S)) MixedTwin.q1a) (app (app S (app S S)) MixedTwin.q1b) :=
  sss_lift MixedTwin.q1_ft

/-- … and not both `S S _`. -/
theorem bad10_notSS : ¬ (IsSS (app (app S (app S S)) MixedTwin.q1a) ∧ IsSS (app (app S (app S S)) MixedTwin.q1b)) := by
  rintro ⟨⟨b, hb⟩, -⟩
  simp at hb

/-- **both sides are in BEKW state 10, which is not a good state**. -/
theorem bad10_st : HnfAut.st (app (app S (app S S)) MixedTwin.q1a) = 10 ∧
    HnfAut.st (app (app S (app S S)) MixedTwin.q1b) = 10 ∧ 10 ∉ TwinElim.goodStates := by
  decide

/-- hence the one-label context `y₀` with this pair satisfies `Labs` at state 10. -/
theorem bad10_labs : Labs (fun _ => app (app S (app S S)) MixedTwin.q1a) (fun _ => app (app S (app S S)) MixedTwin.q1b)
    (GT.c 0) :=
  fun _ _ => ⟨bad10_ft, bad10_notSS⟩

end MixedTwinBare
