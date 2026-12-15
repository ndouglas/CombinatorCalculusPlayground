--! # Stage 521: applied-hole elimination (Lemma E), the side rule, Lemma 2E at two holes, the `S a` state fact
-- R63 (`docs/rta97-r63-recon-2026-12-14.md` §2.1–2.3, [paper, R63, reviewed once]) in the kernel, over `C45.GT α`
-- with `TwinRouteH.fillH`.
--
-- * **Lemma E** (`appliedGE`, `TwinLaw`, `fillH_joinable_of_appliedGE`, `lemmaE`, `lemmaE_conv`): if every
--   occurrence of the constant `c j` in `C′` heads a spine with at least `k` arguments, and the `j`-fillers satisfy the
--   twin law at arity `k` in the strong (closed) form `∀ a₁ … a_k, τ j a⃗ ⟷* τ′ j a⃗` (arguments: all `Term`s), and
--   the two filler maps agree off `j`, then `fillH τ C′ ⟷* fillH τ′ C′`; with `C ⟶* C′` (S-steps, constants inert;
--   `TwinRouteH.fillH_steps`), the same for `C`. Joinability; convertibility by `conv_iff_joinable` (Church–Rosser).
--   No normality, strong normalisation or state hypothesis.
--   `lemmaE_occ` / `lemmaE_pair2_0/1`: agreement off `j` only on the constants occurring in `C` (`fillH_congr`).
--   `twinLaw_of_twinAt`: the closed law from the free-atom `TwinKappa.Free.TwinAt k` of the embeddings.
-- * **The side rule** (`sideRule`) and **the elimination** (`elim_iff`): the fillings at `j` by either twin side are
--   convertible for every filling of the other constants, so an MH instance `C[τ_i, τ_j]` vs `C[τ_i′, τ_j′]` is
--   equivalent to the one-differing-hole instance `C[τ_i, τ_j′]` vs `C[τ_i′, τ_j′]`.
-- * **Lemma 2E at two holes** (`mp`, `pair2`, `lemma2E_0`, `lemma2E_1`): a heterogeneous certificate at the map
--   `(a, b)` ending in the head hole separates every pair of fillings whose head-hole fillers are normal, rh-SUF and in
--   `ClsFH0`, whatever the applied-hole fillers in `ClsFH0 b` are (`TwinRouteH.not_joinable_of_certOKH` with the
--   `ClsH` instance built from two `ClsFH0` fillers).
-- * **The `S a` state fact** (`goodStates`, `d0_not_good`, `st_S_not_good`, `stH_S_not_good`): `d(0, s) ∉ Σ_good`
--   for every state `s`, so no `S a` term (and no `S x` over inert constants, at any state map) has a good state —
--   C65's `S a` half (R63 §2.3 item 2).
-- * **Non-vacuity** (`Ex`): on `S S S (S y₀) (y₁ S)` (κ applied at `y₁`), Lemma E joins the κ₁ / κ₂ fillings for
--   every `y₀`-filler, and Lemma 2E at the map (24, 23) separates P1's sides at `y₀` with either κ side at `y₁`.
--
-- Not here: C65 itself (no arity-≥ 2-strict twin pair at a good state; for `S a b` pairs open), the uncertified maps,
-- the H side; `TwinAt` facts for the census twin pairs other than κ / P1.
import CombinatorCalculusPlayground.Universality.TwinRouteH
import CombinatorCalculusPlayground.Universality.SpineHoleInst
import CombinatorCalculusPlayground.Universality.Phase

open Term

namespace TwinElim

open C45 (GT)
open TwinRouteH (fillH fillH_steps certOKH ClsH)
open TwinFinalHit (ClsFH0 RhSuf)
open HnfAut (st d)

variable {α : Type}

-- ## 1. Lemma E

/-- every occurrence of `c j` heads a spine with at least `k` arguments, `n` arguments already collected. -/
def appAux [DecidableEq α] (j : α) (k : Nat) : Nat → GT α → Bool
  | _, .S => true
  | n, .c i => if i = j then decide (k ≤ n) else true
  | n, .app f x => appAux j k (n + 1) f && appAux j k 0 x

/-- **`appliedGE j k C`**: every occurrence of the constant `c j` in `C` heads a spine with at least `k` arguments. -/
def appliedGE [DecidableEq α] (j : α) (k : Nat) (C : GT α) : Bool := appAux j k 0 C

/-- **The twin law at arity `k`** (closed form): `τ a₁ … a_k ⟷* τ′ a₁ … a_k` for all terms `a⃗`. -/
def TwinLaw (k : Nat) (τ τ' : Term) : Prop := ∀ as : List Term, as.length = k → Joinable (apps τ as) (apps τ' as)

/-- the arity-1 twin law from `∀ a, τ a ⟷* τ′ a` (e.g. `C43P.TwinPair.app`, `TwinKappa.kappa_twin`). -/
theorem TwinLaw.one {τ τ' : Term} (h : ∀ a, Joinable (app τ a) (app τ' a)) : TwinLaw 1 τ τ' := by
  intro as hl
  match as, hl with
  | [a], _ => exact h a

theorem joinList_refl : ∀ as : List Term, JoinList as as
  | [] => .nil
  | a :: as => .cons (Joinable.of_steps (Steps.refl a)) (joinList_refl as)

theorem joinList_length {as bs : List Term} (h : JoinList as bs) : bs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- the induction behind Lemma E: on a spine with `n` collected argument lists `bs ⟷* bs′` (item-wise). -/
theorem elim_aux [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} (hj : TwinLaw k (τ j) (τ' j))
    (ho : ∀ i, i ≠ j → τ i = τ' i) :
    ∀ (t : GT α) (n : Nat) (bs bs' : List Term), appAux j k n t = true → JoinList bs bs' → bs.length = n →
      Joinable (apps (fillH τ t) bs) (apps (fillH τ' t) bs')
  | .S, _, _, _, _, hJ, _ => Joinable.congApps (Joinable.of_steps (Steps.refl _)) hJ
  | .c i, n, bs, bs', h, hJ, hl => by
    simp only [appAux] at h
    show Joinable (apps (τ i) bs) (apps (τ' i) bs')
    split at h
    · rename_i hij
      subst hij
      have hk : k ≤ bs'.length := by rw [joinList_length hJ, hl]; exact of_decide_eq_true h
      have h1 : Joinable (apps (τ i) bs) (apps (τ i) bs') := Joinable.congApps (Joinable.of_steps (Steps.refl _)) hJ
      have h2 : Joinable (apps (τ i) bs') (apps (τ' i) bs') := by
        rw [← List.take_append_drop k bs', apps_append, apps_append]
        refine Joinable.congApps (hj _ ?_) (joinList_refl _)
        rw [List.length_take]; exact Nat.min_eq_left hk
      exact h1.trans h2
    · rename_i hij
      rw [ho i hij]
      exact Joinable.congApps (Joinable.of_steps (Steps.refl _)) hJ
  | .app f x, n, bs, bs', h, hJ, hl => by
    simp only [appAux, Bool.and_eq_true] at h
    show Joinable (apps (fillH τ f) (fillH τ x :: bs)) (apps (fillH τ' f) (fillH τ' x :: bs'))
    have hx := elim_aux hj ho x 0 [] [] h.2 .nil rfl
    exact elim_aux hj ho f (n + 1) _ _ h.1 (.cons (by simpa only [apps] using hx) hJ)
      (by simp only [List.length_cons, hl])

/-- **Lemma E, main step** [kernel]: if every occurrence of `c j` in `C′` has at least `k` arguments, the `j`-fillers
satisfy the twin law at arity `k` and the filler maps agree off `j`, the two fillings of `C′` are joinable. -/
theorem fillH_joinable_of_appliedGE [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} {C' : GT α}
    (hC : appliedGE j k C' = true) (hj : TwinLaw k (τ j) (τ' j)) (ho : ∀ i, i ≠ j → τ i = τ' i) :
    Joinable (fillH τ C') (fillH τ' C') :=
  elim_aux hj ho C' 0 [] [] hC .nil rfl

/-- **Lemma E** [kernel] (R63 §2.1): `C ⟶* C′` by S-steps (constants inert), every occurrence of `c j` in `C′` with
at least `k` arguments, the twin law at arity `k` at `j`, the filler maps equal off `j` ⇒ `C[τ] ⟷* C[τ′]`. -/
theorem lemmaE [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} {C C' : GT α} (hs : C45.GT.Steps C C')
    (hC : appliedGE j k C' = true) (hj : TwinLaw k (τ j) (τ' j)) (ho : ∀ i, i ≠ j → τ i = τ' i) :
    Joinable (fillH τ C) (fillH τ' C) :=
  (Joinable.of_steps (fillH_steps hs)).trans
    ((fillH_joinable_of_appliedGE hC hj ho).trans (Joinable.of_steps (fillH_steps hs)).symm)

/-- **Lemma E, convertibility form** [kernel]: the same with `RS.SK.Conv` (Church–Rosser, `conv_iff_joinable`). -/
theorem lemmaE_conv [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} {C C' : GT α} (hs : C45.GT.Steps C C')
    (hC : appliedGE j k C' = true) (hj : TwinLaw k (τ j) (τ' j)) (ho : ∀ i, i ≠ j → τ i = τ' i) :
    RS.SK.Conv (fillH τ C) (fillH τ' C) :=
  conv_iff_joinable.mpr (lemmaE hs hC hj ho)

/-- `ρ` with the constant `j` filled by `x`. -/
def upd [DecidableEq α] (ρ : α → Term) (j : α) (x : Term) : α → Term := fun i => if i = j then x else ρ i

theorem upd_self [DecidableEq α] (ρ : α → Term) (j : α) (x : Term) : upd ρ j x j = x :=
  if_pos rfl

theorem upd_ne [DecidableEq α] (ρ : α → Term) {i j : α} (x : Term) (h : i ≠ j) : upd ρ j x i = ρ i :=
  if_neg h

/-- **The side rule** [kernel] (R63 §2.1 (b)): the contexts built with either twin side at the applied hole `j` are
convertible for every filling `ρ` of the other constants. -/
theorem sideRule [DecidableEq α] {j : α} {k : Nat} {x x' : Term} {C C' : GT α} (hs : C45.GT.Steps C C')
    (hC : appliedGE j k C' = true) (hj : TwinLaw k x x') (ρ : α → Term) :
    Joinable (fillH (upd ρ j x) C) (fillH (upd ρ j x') C) :=
  lemmaE hs hC (by rw [upd_self, upd_self]; exact hj) (fun i h => by rw [upd_ne _ _ h, upd_ne _ _ h])

/-- **The elimination** [kernel] (R63 §2.1 (a)): under Lemma E's hypotheses at `j`, the MH instance
`C[τ]` vs `C[τ′]` is equivalent to the instance with `τ′ j` at `j` on both sides (only the other constants differ). -/
theorem elim_iff [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} {C C' : GT α} (hs : C45.GT.Steps C C')
    (hC : appliedGE j k C' = true) (hj : TwinLaw k (τ j) (τ' j)) :
    Joinable (fillH τ C) (fillH τ' C) ↔ Joinable (fillH (upd τ j (τ' j)) C) (fillH τ' C) := by
  have hm : Joinable (fillH τ C) (fillH (upd τ j (τ' j)) C) :=
    lemmaE hs hC (by rw [upd_self]; exact hj) (fun i h => (upd_ne _ _ h).symm)
  exact ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩

/-- the constant `c i` occurs in `C`. -/
def occursC [DecidableEq α] (i : α) : GT α → Bool
  | .S => false
  | .c k => decide (k = i)
  | .app f x => occursC i f || occursC i x

/-- **fillings depend only on the occurring constants** [kernel]. -/
theorem fillH_congr [DecidableEq α] {τ τ' : α → Term} :
    ∀ C : GT α, (∀ i, occursC i C = true → τ i = τ' i) → fillH τ C = fillH τ' C
  | .S, _ => rfl
  | .c k, h => h k (decide_eq_true rfl)
  | .app f x, h => by
    show app (fillH τ f) (fillH τ x) = app (fillH τ' f) (fillH τ' x)
    rw [fillH_congr f (fun i hi => h i (by simp only [occursC, hi, Bool.true_or])),
      fillH_congr x (fun i hi => h i (by simp only [occursC, hi, Bool.or_true]))]

/-- **Lemma E, occurring-constants form** [kernel] (R63 §2.1 literally): the filler maps need to agree off `j` only
on the constants occurring in `C`. -/
theorem lemmaE_occ [DecidableEq α] {j : α} {k : Nat} {τ τ' : α → Term} {C C' : GT α} (hs : C45.GT.Steps C C')
    (hC : appliedGE j k C' = true) (hj : TwinLaw k (τ j) (τ' j))
    (ho : ∀ i, i ≠ j → occursC i C = true → τ i = τ' i) : Joinable (fillH τ C) (fillH τ' C) := by
  have h1 : Joinable (fillH τ C) (fillH (upd τ j (τ' j)) C) :=
    lemmaE hs hC (by rw [upd_self]; exact hj) (fun i h => (upd_ne _ _ h).symm)
  have h2 : fillH (upd τ j (τ' j)) C = fillH τ' C := fillH_congr C fun i hi =>
    if h : i = j then by subst h; exact upd_self _ _ _ else by rw [upd_ne _ _ h]; exact ho i h hi
  rwa [h2] at h1

-- ### The closed twin law from the free-atom twin notion (`TwinKappa.Free.TwinAt`)

/-- `ρ 1, …, ρ n`. -/
def argsL (ρ : Nat → Term) : Nat → List Term
  | 0 => []
  | n + 1 => argsL ρ n ++ [ρ (n + 1)]

theorem fillH_appN (ρ : Nat → Term) (x : GT Nat) :
    ∀ n, fillH ρ (TwinKappa.Free.appN x n) = apps (fillH ρ x) (argsL ρ n)
  | 0 => rfl
  | n + 1 => by
    show app (fillH ρ (TwinKappa.Free.appN x n)) (ρ (n + 1)) = apps (fillH ρ x) (argsL ρ n ++ [ρ (n + 1)])
    rw [fillH_appN ρ x n, apps_append]
    rfl

theorem argsL_congr {ρ ρ' : Nat → Term} : ∀ n, (∀ i, i ≤ n → ρ i = ρ' i) → argsL ρ n = argsL ρ' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [argsL]
    rw [argsL_congr n (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

theorem argsL_surj : ∀ (n : Nat) (as : List Term), as.length = n → ∃ ρ : Nat → Term, argsL ρ n = as
  | 0, [], _ => ⟨fun _ => S, rfl⟩
  | 0, _ :: _, h => absurd h (Nat.succ_ne_zero _)
  | n + 1, [], h => absurd h.symm (Nat.succ_ne_zero _)
  | n + 1, a :: t, h => by
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    have hl : (a :: t).dropLast.length = n := by rw [List.length_dropLast, h]; rfl
    obtain ⟨ρ, hρ⟩ := argsL_surj n _ hl
    refine ⟨fun i => if i = n + 1 then (a :: t).getLast hne else ρ i, ?_⟩
    show argsL _ n ++ [_] = _
    rw [argsL_congr (ρ' := ρ) n (fun i hi => if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hi))), hρ]
    show (a :: t).dropLast ++ [if n + 1 = n + 1 then (a :: t).getLast hne else ρ (n + 1)] = a :: t
    rw [if_pos rfl]
    exact List.dropLast_concat_getLast hne

/-- an embedded (constant-free) term is its own filling. -/
theorem fillH_emb (ρ : Nat → Term) : ∀ {τ : Term} {x : GT Nat}, TwinKappa.emb τ = some x → fillH ρ x = τ
  | .S, _, h => by rw [TwinEQ.emb_S h]; rfl
  | .K, _, h => by simp [TwinKappa.emb] at h
  | .app _ _, _, h => by
    obtain ⟨f', y', hf, hy, rfl⟩ := TwinEQ.emb_app h
    show app (fillH ρ f') (fillH ρ y') = _
    rw [fillH_emb ρ hf, fillH_emb ρ hy]

/-- **free-atom twins satisfy the closed twin law** [kernel]: `TwinAt k x y` for the embeddings of `τ`, `τ′` gives
`TwinLaw k τ τ′` (substitute the atoms `c 1 … c k` by the arguments; `fillH_steps`). -/
theorem twinLaw_of_twinAt {k : Nat} {τ τ' : Term} {x y : GT Nat} (hx : TwinKappa.emb τ = some x)
    (hy : TwinKappa.emb τ' = some y) (h : TwinKappa.Free.TwinAt k x y) : TwinLaw k τ τ' := by
  intro as hl
  obtain ⟨ρ, hρ⟩ := argsL_surj k as hl
  obtain ⟨w, h1, h2⟩ := h
  rw [← hρ, ← fillH_emb ρ hx, ← fillH_emb ρ hy, ← fillH_appN, ← fillH_appN]
  exact ⟨fillH ρ w, fillH_steps h1, fillH_steps h2⟩

/-- κ's closed twin law, from its free-atom twin law. -/
theorem kappa_twinLaw : TwinLaw 1 TwinKappa.κ₁ TwinKappa.κ₂ :=
  twinLaw_of_twinAt TwinKappa.emb_kappa.1 TwinKappa.emb_kappa.2 TwinKappa.Free.kappa_twinAt1

-- ## 2. Lemma 2E at two holes

/-- the two-constant state map `c₀ ↦ a`, `cᵢ ↦ b` (`i ≥ 1`). -/
def mp (a b : Nat) : Nat → Nat
  | 0 => a
  | _ => b

/-- the two-constant filler map `c₀ ↦ x`, `cᵢ ↦ z` (`i ≥ 1`). -/
def pair2 (x z : Term) : Nat → Term
  | 0 => x
  | _ => z

theorem clsH_pair2 {a b : Nat} {x z : Term} (cx : ClsFH0 a x) (cz : ClsFH0 b z) : ClsH (mp a b) (pair2 x z)
  | 0 => cx
  | _ + 1 => cz

/-- **Lemma 2E, head hole `c₀`** [kernel] (R63 §2.2): a certificate at `(a, b)` ending in `c₀` separates the fillings
by `(x₁, z₁)` and `(x₂, z₂)` whenever `x₁, x₂ ∈ ClsFH0 a` are normal and rh-SUF; `z₁, z₂ ∈ ClsFH0 b` are arbitrary
(any arity, any relation between them, equal included). -/
theorem lemma2E_0 {a b : Nat} {x₁ x₂ z₁ z₂ : Term} (cx₁ : ClsFH0 a x₁) (cx₂ : ClsFH0 a x₂) (cz₁ : ClsFH0 b z₁)
    (cz₂ : ClsFH0 b z₂) (hn₁ : NormalForm x₁) (hn₂ : NormalForm x₂) (hsuf : RhSuf x₁ x₂) {C : GT Nat}
    {ps : List (List Bool)} {β : List SpineBottom.Tok} (h : certOKH (mp a b) 0 C ps β = true) :
    ¬ Joinable (fillH (pair2 x₁ z₁) C) (fillH (pair2 x₂ z₂) C) :=
  TwinRouteH.not_joinable_of_certOKH (j := 0) (clsH_pair2 cx₁ cz₁) (clsH_pair2 cx₂ cz₂) hn₁ hn₂ hsuf h

/-- **Lemma 2E, head hole `c₁`** [kernel]: the same with the roles of the constants exchanged. -/
theorem lemma2E_1 {a b : Nat} {x₁ x₂ z₁ z₂ : Term} (cx₁ : ClsFH0 a x₁) (cx₂ : ClsFH0 a x₂) (cz₁ : ClsFH0 b z₁)
    (cz₂ : ClsFH0 b z₂) (hn₁ : NormalForm z₁) (hn₂ : NormalForm z₂) (hsuf : RhSuf z₁ z₂) {C : GT Nat}
    {ps : List (List Bool)} {β : List SpineBottom.Tok} (h : certOKH (mp a b) 1 C ps β = true) :
    ¬ Joinable (fillH (pair2 x₁ z₁) C) (fillH (pair2 x₂ z₂) C) :=
  TwinRouteH.not_joinable_of_certOKH (j := 1) (clsH_pair2 cx₁ cz₁) (clsH_pair2 cx₂ cz₂) hn₁ hn₂ hsuf h

/-- all constants of `C` are `c₀` or `c₁`. -/
def constsLE1 : GT Nat → Bool
  | .S => true
  | .c k => decide (k ≤ 1)
  | .app f x => constsLE1 f && constsLE1 x

theorem constsLE1_occ : ∀ {C : GT Nat} {i : Nat}, constsLE1 C = true → occursC i C = true → i ≤ 1
  | .S, _, _, h => by simp [occursC] at h
  | .c k, i, h1, h2 => by
    simp only [occursC, decide_eq_true_eq] at h2
    subst h2; exact of_decide_eq_true h1
  | .app f x, _, h1, h2 => by
    simp only [constsLE1, Bool.and_eq_true] at h1
    simp only [occursC, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact constsLE1_occ h1.1 h2
    · exact constsLE1_occ h1.2 h2

/-- **Lemma E with `pair2` maps, applied hole `c₀`** [kernel]. -/
theorem lemmaE_pair2_0 {k : Nat} {x x' z : Term} {C C' : GT Nat} (hs : C45.GT.Steps C C')
    (hC : appliedGE 0 k C' = true) (hj : TwinLaw k x x') : Joinable (fillH (pair2 x z) C) (fillH (pair2 x' z) C) :=
  lemmaE hs hC hj fun i h => by
    match i, h with
    | 0, h => exact absurd rfl h
    | _ + 1, _ => rfl

/-- **Lemma E with `pair2` maps, applied hole `c₁`** [kernel]: needs only `c₀`, `c₁` to occur in `C`. -/
theorem lemmaE_pair2_1 {k : Nat} {x z z' : Term} {C C' : GT Nat} (hs : C45.GT.Steps C C')
    (hC : appliedGE 1 k C' = true) (hj : TwinLaw k z z') (h01 : constsLE1 C = true) :
    Joinable (fillH (pair2 x z) C) (fillH (pair2 x z') C) :=
  lemmaE_occ hs hC hj fun i h hi => by
    have hle := constsLE1_occ h01 hi
    match i, h, hle with
    | 0, _, _ => rfl
    | 1, h, _ => exact absurd rfl h
    | n + 2, _, hle => exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero n)

-- ## 3. The `S a` state fact (C65's `S a` half)

/-- the nine good BEKW states Σ_good. -/
def goodStates : List Nat := [22, 23, 24, 25, 28, 29, 30, 32, 33]

/-- **`d(0, s) ∉ Σ_good` for every state `s < 35`** [kernel, decide] (complete check of row 0 of the BEKW table). -/
theorem d0_not_good : ∀ s, s < 35 → d 0 s ∉ goodStates := by decide

/-- **No `S a` term has a good state** [kernel]: `st (S a) = d(0, st a)`. -/
theorem st_S_not_good (a : Term) : st (app S a) ∉ goodStates := d0_not_good _ (HnfAut.st_lt a)

/-- **the same over inert constants** [kernel]: at every state map `σ` with values below 35, `S x` is never good. -/
theorem stH_S_not_good {σ : α → Nat} (hσ : ∀ i, σ i < 35) (x : GT α) :
    TwinRouteH.stH σ (.app .S x) ∉ goodStates := d0_not_good _ (TwinRouteH.stH_lt hσ x)

/-- hence a filling `S a` never sits at a good state of a filler class: `ClsFH0 σ (S a)` forces `σ ∉ Σ_good`. -/
theorem not_good_of_clsFH0_S {σ : Nat} {a : Term} (c : ClsFH0 σ (app S a)) : σ ∉ goodStates :=
  c.hst ▸ st_S_not_good a

-- ## 4. Certificate and elimination bundles (consumed by the generated `TwinHeadHoleCerts*.lean`)

/-- a heterogeneous two-constant certificate: the map `(a, b)` (`c₀ ↦ a`, `cᵢ ↦ b`), the final constant `fin`, the
context `C`, the redex paths `ps` and the tokens `β`. -/
structure HCert where
  a : Nat
  b : Nat
  fin : Nat
  C : GT Nat
  ps : List (List Bool)
  β : List SpineBottom.Tok

/-- the certificate passes `certOKH`. -/
def HCert.ok (e : HCert) : Bool := certOKH (mp e.a e.b) e.fin e.C e.ps e.β

/-- every certificate of the bundle passes. -/
def bundleOK (L : List HCert) : Bool := L.all HCert.ok

/-- every entry of the bundle fails (negative controls). -/
def bundleNeg (L : List HCert) : Bool := L.all fun e => !e.ok

theorem bundleOK_mem {L : List HCert} (h : bundleOK L = true) {e : HCert} (he : e ∈ L) : e.ok = true :=
  List.all_eq_true.mp h e he

/-- **bundle soundness** [kernel]: every entry is heterogeneous final-hit exposure at its final constant. -/
theorem bundleOK_sound {L : List HCert} (h : bundleOK L = true) :
    ∀ e ∈ L, TwinRouteH.XEFH0H (mp e.a e.b) e.fin e.C :=
  fun _ he => TwinRouteH.certOKH_sound (bundleOK_mem h he)

/-- **a passing certificate separates** [kernel] (Lemma 2E at the bundle's map): fillers in `ClsFH0 a` at `c₀`, in
`ClsFH0 b` at `c₁`; the final constant's fillers normal and rh-SUF; the other constant's fillers arbitrary. -/
theorem HCert.separates {e : HCert} (h : e.ok = true) {x₁ x₂ z₁ z₂ : Term} (cx₁ : ClsFH0 e.a x₁)
    (cx₂ : ClsFH0 e.a x₂) (cz₁ : ClsFH0 e.b z₁) (cz₂ : ClsFH0 e.b z₂) (hn₁ : NormalForm (pair2 x₁ z₁ e.fin))
    (hn₂ : NormalForm (pair2 x₂ z₂ e.fin)) (hsuf : RhSuf (pair2 x₁ z₁ e.fin) (pair2 x₂ z₂ e.fin)) :
    ¬ Joinable (fillH (pair2 x₁ z₁) e.C) (fillH (pair2 x₂ z₂) e.C) :=
  TwinRouteH.not_joinable_of_certOKH (clsH_pair2 cx₁ cz₁) (clsH_pair2 cx₂ cz₂) hn₁ hn₂ hsuf h

/-- an elimination row: the context `C`, the applied hole `j`, and redex paths `ps` from `C` to `C′` (empty: `C′ = C`)
in which `c j` occurs only applied. The kernel checks only that the paths are S-steps and `appliedGE j 1 C′`; that a
non-empty `ps` is the leftmost-outermost route to the R₀ normal form is a Python fact, not used by Lemma E. -/
structure HRow where
  C : GT Nat
  j : Nat
  ps : List (List Bool)

/-- the row's check: only `c₀`, `c₁` occur in `C`, and `ps` replays from `C` to some `C′` with `appliedGE j 1 C′`. -/
def HRow.ok (r : HRow) : Bool :=
  constsLE1 r.C &&
  match TwinRouteH.replayH r.ps r.C with
  | some C' => appliedGE r.j 1 C'
  | none => false

def rowsOK (L : List HRow) : Bool := L.all HRow.ok

theorem HRow.ok_consts {r : HRow} (h : r.ok = true) : constsLE1 r.C = true := by
  simp only [HRow.ok, Bool.and_eq_true] at h
  exact h.1

theorem HRow.ok_sound {r : HRow} (h : r.ok = true) : ∃ C', C45.GT.Steps r.C C' ∧ appliedGE r.j 1 C' = true := by
  simp only [HRow.ok, Bool.and_eq_true] at h
  have h2 := h.2
  split at h2
  · rename_i C' hC'
    exact ⟨C', TwinRouteH.replayH_sound r.ps hC', h2⟩
  · cases h2

/-- **Lemma E at a checked row, `pair2` form** [kernel]: an arity-1 twin pair at the row's applied hole gives
convertible `pair2` fillings (the other constant's filler fixed). -/
theorem HRow.joinable_pair2 {r : HRow} (h : r.ok = true) {x x' z z' : Term}
    (h0 : r.j = 0 → TwinLaw 1 x x' ∧ z = z') (h1 : r.j = 1 → TwinLaw 1 z z' ∧ x = x') (hj : r.j = 0 ∨ r.j = 1) :
    Joinable (fillH (pair2 x z) r.C) (fillH (pair2 x' z') r.C) := by
  obtain ⟨C', hs, hC'⟩ := HRow.ok_sound h
  rcases hj with hj | hj
  · obtain ⟨hl, rfl⟩ := h0 hj
    rw [hj] at hC'
    exact lemmaE_pair2_0 hs hC' hl
  · obtain ⟨hl, rfl⟩ := h1 hj
    rw [hj] at hC'
    exact lemmaE_pair2_1 hs hC' hl (HRow.ok_consts h)

/-- **Lemma E at a checked row** [kernel]: an arity-1 twin pair at the applied hole gives convertible fillings for
every filling of the other constants. -/
theorem HRow.sideRule {r : HRow} (h : r.ok = true) {x x' : Term} (hx : ∀ v, Joinable (app x v) (app x' v))
    (ρ : Nat → Term) : Joinable (fillH (upd ρ r.j x) r.C) (fillH (upd ρ r.j x') r.C) := by
  obtain ⟨C', hs, hC'⟩ := HRow.ok_sound h
  exact TwinElim.sideRule hs hC' (TwinLaw.one hx) ρ

theorem rowsOK_sound {L : List HRow} (h : rowsOK L = true) :
    ∀ r ∈ L, ∃ C', C45.GT.Steps r.C C' ∧ appliedGE r.j 1 C' = true :=
  fun r hr => HRow.ok_sound (List.all_eq_true.mp h r hr)

/-- every certificate of `L` has a row in `R` on the same context whose applied hole is the other constant. -/
def pairedOK (L : List HCert) (R : List HRow) : Bool :=
  L.all fun e => R.any fun r => decide (r.C = e.C) && decide (r.j = 1 - e.fin)

/-- **certificate ↔ row pairing** [kernel]: the elimination hole of each certificate's context is its non-final
constant. -/
theorem pairedOK_sound {L : List HCert} {R : List HRow} (h : pairedOK L R = true) :
    ∀ e ∈ L, ∃ r ∈ R, r.C = e.C ∧ r.j = 1 - e.fin := by
  intro e he
  have h1 := List.all_eq_true.mp h e he
  obtain ⟨r, hr, hr2⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2
  exact ⟨r, hr, hr2⟩

-- literals for the generated files.
namespace Lit
/-- `S` -/
abbrev s : GT Nat := .S
/-- the constant `c₀` (`y₀`) -/
abbrev y0 : GT Nat := .c 0
/-- the constant `c₁` (`y₁`) -/
abbrev y1 : GT Nat := .c 1
/-- application -/
abbrev a : GT Nat → GT Nat → GT Nat := .app
end Lit

-- ## 5. Non-vacuity

namespace Ex

open TwinKappa (κ₁ κ₂)

/-- `S S S (S y₀) (y₁ S)`: the first of R62's 184 head-hole placements; `y₁` occurs only applied (one argument). -/
def C0 : GT Nat := .app (.app (.app (.app .S .S) .S) (.app .S (.c 0))) (.app (.c 1) .S)

theorem C0_applied : appliedGE 1 1 C0 = true := by decide

/-- **Lemma E, non-vacuity** [kernel]: κ₁ / κ₂ at the applied hole `y₁` give convertible fillings, whatever fills
`y₀`. -/
theorem C0_kappa_joinable (ρ : Term) : Joinable (fillH (pair2 ρ κ₁) C0) (fillH (pair2 ρ κ₂) C0) :=
  sideRule (.refl _) C0_applied (TwinLaw.one TwinKappa.kappa_twin.1) (pair2 ρ κ₁)

/-- the certificate of `C0` at the map (24, 23) ending in `y₀` (one head step, then `[na, na, s1]`). -/
theorem C0_cert : certOKH (mp 24 23) 0 C0 [[false], [], []] [.na, .na, .s1] = true := by decide +kernel

theorem cls_twin₁ : ClsFH0 24 twin₁ :=
  ⟨C43P.tp_P1.k₁, SpineHole.anchored_of_normal C43P.tp_P1.k₁ C43P.tp_P1.n₁, SpineHole.cls_P1.2.2.1⟩
theorem cls_twin₂ : ClsFH0 24 twin₂ :=
  ⟨C43P.tp_P1.k₂, SpineHole.anchored_of_normal C43P.tp_P1.k₂ C43P.tp_P1.n₂, SpineHole.cls_P1.2.2.2⟩
theorem cls_κ₁ : ClsFH0 23 κ₁ :=
  ⟨(kFree_iff).1 rfl, SpineHole.anchored_of_normal ((kFree_iff).1 rfl) TwinOmega.kappa_normal.1, by decide⟩
theorem cls_κ₂ : ClsFH0 23 κ₂ :=
  ⟨(kFree_iff).1 rfl, SpineHole.anchored_of_normal ((kFree_iff).1 rfl) TwinOmega.kappa_normal.2, by decide⟩

theorem P1_rhSuf : RhSuf twin₁ twin₂ :=
  TwinFinalHit.rhSuf_of_rh_eq C43P.tp_P1.ne (SpineHole.cls_P1.1.trans SpineHole.cls_P1.2.1.symm)

/-- **Lemma 2E, non-vacuity** [kernel]: P1's sides at the head hole `y₀`, κ's sides at `y₁` (different on the two
sides): not joinable. -/
theorem C0_P1_kappa : ¬ Joinable (fillH (pair2 twin₁ κ₁) C0) (fillH (pair2 twin₂ κ₂) C0) :=
  lemma2E_0 cls_twin₁ cls_twin₂ cls_κ₁ cls_κ₂ C43P.tp_P1.n₁ C43P.tp_P1.n₂ P1_rhSuf C0_cert

/-- the one-differing-hole instance (the side rule's D-level form) is separated by the same certificate. -/
theorem C0_P1_kappa₂ : ¬ Joinable (fillH (pair2 twin₁ κ₂) C0) (fillH (pair2 twin₂ κ₂) C0) :=
  lemma2E_0 cls_twin₁ cls_twin₂ cls_κ₂ cls_κ₂ C43P.tp_P1.n₁ C43P.tp_P1.n₂ P1_rhSuf C0_cert

/-- **the elimination, non-vacuity** [kernel]: by `elim_iff` the two-differing-hole instance is equivalent to the
one-differing-hole instance (consistent with `C0_P1_kappa` / `C0_P1_kappa₂`). -/
theorem C0_elim : Joinable (fillH (pair2 twin₁ κ₁) C0) (fillH (pair2 twin₂ κ₂) C0) ↔
    Joinable (fillH (upd (pair2 twin₁ κ₁) 1 κ₂) C0) (fillH (pair2 twin₂ κ₂) C0) :=
  elim_iff (.refl _) C0_applied (TwinLaw.one TwinKappa.kappa_twin.1)

end Ex

end TwinElim
