--! # Stage 539: Lemma B, Pre*(τ), Lemma L₀, Corollary B1 and Proposition F* in the kernel
-- R73 §1 (`docs/rta97-r73-recon-2026-12-16.md`, [paper, R73, reviewed once]) in the kernel. All on `Tm = GT Bool`
-- (S-steps only; `y = c true` an inert atom), with transfers to K-free `Term`s.
--
-- * **Pre\*** (`Pre τ u` := `u ⟶* τ`): closed under `⟵` (`pre_back`); **finite** for every `τ` because an S-step never
--   erases (`lc_step`: the leaf count never decreases), so `P(τ)` lies in the finite list `upTo (lc τ)` of all terms
--   with at most `lc τ` leaves (`pre_finite`). A one-step preimage function `pre1` (sound and complete: `mem_pre1`),
--   a BFS `preStar` and a checked closure (`preOK`, `mem_preStar_iff`) compute it; for the eight P1–P4 sides
--   `|P(τ)| = 1, 3, 1, 4, 2, 5, 1, 2` (`preStar_card`, R73 §1.2), every element `S A′ B′` (`preStar_shape`).
-- * **Lemma B** (`lemmaB_a`, `lemmaB_b`, `lemmaB`): some reduct of `t` contains `τ` unapplied ⇔ some reduct contains an
--   element of `P(τ)` unapplied (a); if `t` itself has no element of `P(τ)` unapplied, ⇔ some reduct contains a redex
--   `S a b c` with `b c ∈ P(τ)` (b); so ⇔ some reduct matches `Π(τ)`. Normality of `τ` is **not** needed. The last-step
--   case analysis of R73 is `back_arg` (one step backwards, by induction on the step).
-- * **Term form** (`lemmaB_term`, `h1_iff_pi`): for K-free terms the same with `Term` reductions and `ArgOcc`; `H₁`
--   is the avoidance of `Π(τ¹)` by the reducts of the pure filling.
-- * **Lemma L₀** (`lemmaL0`, `lemmaL0_term`): for `τ² = S A₂ B₂` normal and y-free, the reductions of `v[y := τ²]` are
--   exactly the images of the reductions of `v` in the two-rule system `R_y` (S-rule + `y a → A₂ a (B₂ a)`).
-- * **Corollary B1** (`corB1`, `corB1_nest`): `H₁ ⇔` no `R_y`-reduct `v` of `C[y]` has `Π(τ¹)` in `v[y := τ²]`; with
--   non-nesting, `⇔` no `R_y`-reduct of `C[y]` has `τ¹` unapplied. **TF** (`TF`, `tf_iff_pi`): `TF_s ⇔` no S-reduct of
--   `C[y]` matches `Π(τ_s)`; `H₁ ⇒ TF₁` (`tf_of_h1`: TF is the y-rule-free half). **Proposition F\***
--   (`propFStar`): a frozen context (`y` never applied in an S-reduct of `C[y]`) with non-nesting sides and `TF₁` has
--   `H₁`; non-nesting holds at P1–P4 (`nn_P1`–`nn_P4`). R73's y-free form of B1 (Π(τ¹) matched in the `R_y`-reduct
--   itself, with the `τ² c` case) is not formalised: `corB1` evaluates Π in `v[y := τ²]`.
import CombinatorCalculusPlayground.Universality.TwinPStar

set_option autoImplicit false

open Term

namespace TwinLemmaB

open C45 (GT Tm)
open TwinObstr (toY)
open TwinPP (ofT sub hasY GSub)
open TwinPStar (TArgIn ArgOcc ArgIn H₁ PSide)

-- ## 1. Unapplied occurrences, Pre*, the pattern Π

/-- `X` occurs **unapplied** in `w`: `w = X`, or `X` is the argument of an application node of `w`. -/
def UOcc (X w : Tm) : Prop := w = X ∨ TArgIn X w

/-- **`P(τ) = Pre*(τ)`**: `u ⟶* τ`. -/
def Pre (τ u : Tm) : Prop := GT.Steps u τ

theorem pre_refl (τ : Tm) : Pre τ τ := .refl τ

/-- `P(τ)` is closed under `⟵`. -/
theorem pre_back {τ u v : Tm} (h : GT.Step u v) (hv : Pre τ v) : Pre τ u := .tail h hv

/-- an element of `P(τ)` unapplied in `w`. -/
def UPre (τ w : Tm) : Prop := ∃ u, Pre τ u ∧ UOcc u w

/-- a redex `S a b c` (anywhere in `w`) with `b c ∈ P(τ)`. -/
def RedexPat (τ w : Tm) : Prop := ∃ a b c, GSub (.app (.app (.app .S a) b) c) w ∧ Pre τ (.app b c)

/-- **the pattern `Π(τ)`** (R73 §1.1). -/
def Pi (τ w : Tm) : Prop := UPre τ w ∨ RedexPat τ w

/-- some reduct of `t` has property `P`. -/
def Reach (P : Tm → Prop) (t : Tm) : Prop := ∃ w, GT.Steps t w ∧ P w

-- ## 2. Lemma B

/-- **one step backwards** [kernel] (R73 §1.1, the case analysis of (b) ⇒): an argument occurrence of `u ∈ P(τ)`
after a step `w ⟶ w'` was an argument occurrence of an element of `P(τ)` before, or the step contracted a redex
`S a b c` with `u = b c`. -/
theorem back_arg {τ : Tm} {w w' : Tm} (hs : GT.Step w w') :
    ∀ {u : Tm}, TArgIn u w' → Pre τ u → (∃ u', Pre τ u' ∧ TArgIn u' w) ∨ RedexPat τ w := by
  induction hs with
  | S_red a b c =>
    intro u hu hp
    cases hu with
    | here => exact .inr ⟨a, b, c, .refl _, hp⟩
    | left h =>
      cases h with
      | here => exact .inl ⟨c, hp, .here _⟩
      | left h => exact .inl ⟨u, hp, .left (.left (.right h))⟩
      | right h => exact .inl ⟨u, hp, .right h⟩
    | right h =>
      cases h with
      | here => exact .inl ⟨c, hp, .here _⟩
      | left h => exact .inl ⟨u, hp, .left (.right h)⟩
      | right h => exact .inl ⟨u, hp, .right h⟩
  | @appL f f' x s ih =>
    intro u hu hp
    cases hu with
    | here => exact .inl ⟨x, hp, .here _⟩
    | left h =>
      rcases ih h hp with ⟨u', hp', h'⟩ | ⟨a, b, c, hg, hp'⟩
      · exact .inl ⟨u', hp', .left h'⟩
      · exact .inr ⟨a, b, c, .left hg, hp'⟩
    | right h => exact .inl ⟨u, hp, .right h⟩
  | @appR f x x' s ih =>
    intro u hu hp
    cases hu with
    | here => exact .inl ⟨x, pre_back s hp, .here _⟩
    | left h => exact .inl ⟨u, hp, .left h⟩
    | right h =>
      rcases ih h hp with ⟨u', hp', h'⟩ | ⟨a, b, c, hg, hp'⟩
      · exact .inl ⟨u', hp', .right h'⟩
      · exact .inr ⟨a, b, c, .right hg, hp'⟩

/-- one step backwards for unapplied occurrences (the root case: `P(τ)` is closed under `⟵`). -/
theorem back_upre {τ w w' : Tm} (hs : GT.Step w w') (h : UPre τ w') : UPre τ w ∨ RedexPat τ w := by
  obtain ⟨u, hp, rfl | ha⟩ := h
  · exact .inl ⟨w, pre_back hs hp, .inl rfl⟩
  · rcases back_arg hs ha hp with ⟨u', hp', h'⟩ | hr
    · exact .inl ⟨u', hp', .inr h'⟩
    · exact .inr hr

/-- backwards along a reduction: an unapplied `P(τ)` element in a reduct comes from one in `t` or from a redex
pattern in an earlier reduct. -/
theorem back_steps {τ t w : Tm} (hs : GT.Steps t w) : UPre τ w → UPre τ t ∨ Reach (RedexPat τ) t := by
  induction hs with
  | refl => exact .inl
  | tail s _ ih =>
    intro h
    rcases ih h with h' | ⟨w₀, hw, hr⟩
    · rcases back_upre s h' with h'' | hr
      · exact .inl h''
      · exact .inr ⟨_, .refl _, hr⟩
    · exact .inr ⟨w₀, .tail s hw, hr⟩

/-- reducing an argument occurrence in place keeps it an argument. -/
theorem targ_steps {u u' : Tm} (hu : GT.Steps u u') : ∀ {w : Tm}, TArgIn u w → ∃ w', GT.Steps w w' ∧ TArgIn u' w' := by
  intro w h
  induction h with
  | here f => exact ⟨_, hu.congR, .here f⟩
  | left _ ih =>
    obtain ⟨w', s, h'⟩ := ih
    exact ⟨_, s.congL, .left h'⟩
  | right _ ih =>
    obtain ⟨w', s, h'⟩ := ih
    exact ⟨_, s.congR, .right h'⟩

theorem uocc_steps {u u' w : Tm} (hu : GT.Steps u u') (h : UOcc u w) : ∃ w', GT.Steps w w' ∧ UOcc u' w' := by
  rcases h with rfl | h
  · exact ⟨u', hu, .inl rfl⟩
  · obtain ⟨w', s, h'⟩ := targ_steps hu h
    exact ⟨w', s, .inr h'⟩

/-- contracting a redex `S a b c` in place makes `b c` an argument. -/
theorem redex_step {a b c : Tm} : ∀ {w : Tm}, GSub (.app (.app (.app .S a) b) c) w →
    ∃ w', GT.Step w w' ∧ TArgIn (.app b c) w' := by
  intro w h
  induction h with
  | refl => exact ⟨_, .S_red a b c, .here _⟩
  | left _ ih =>
    obtain ⟨w', s, h'⟩ := ih
    exact ⟨_, .appL s, .left h'⟩
  | right _ ih =>
    obtain ⟨w', s, h'⟩ := ih
    exact ⟨_, .appR s, .right h'⟩

theorem reach_of_upre {τ t : Tm} (h : Reach (UPre τ) t) : Reach (UOcc τ) t := by
  obtain ⟨w, hs, u, hp, ho⟩ := h
  obtain ⟨w', s, h'⟩ := uocc_steps hp ho
  exact ⟨w', hs.trans s, h'⟩

theorem reach_of_redex {τ t : Tm} (h : Reach (RedexPat τ) t) : Reach (UOcc τ) t := by
  obtain ⟨w, hs, a, b, c, hg, hp⟩ := h
  obtain ⟨w', s, ha⟩ := redex_step hg
  obtain ⟨w'', s', h'⟩ := uocc_steps hp (.inr ha)
  exact ⟨w'', hs.trans (.tail s s'), h'⟩

/-- **Lemma B (a)** [kernel] (R73 §1.1): a reduct of `t` contains `τ` unapplied ⇔ a reduct of `t` contains an element
of `P(τ)` unapplied. -/
theorem lemmaB_a {τ t : Tm} : Reach (UOcc τ) t ↔ Reach (UPre τ) t :=
  ⟨fun ⟨w, hs, h⟩ => ⟨w, hs, τ, pre_refl τ, h⟩, reach_of_upre⟩

/-- **Lemma B (b)** [kernel] (R73 §1.1): if `t` has no element of `P(τ)` unapplied, a reduct of `t` contains `τ`
unapplied ⇔ a reduct of `t` contains a redex `S a b c` with `b c ∈ P(τ)`. -/
theorem lemmaB_b {τ t : Tm} (h₀ : ¬ UPre τ t) : Reach (UOcc τ) t ↔ Reach (RedexPat τ) t := by
  refine ⟨fun ⟨w, hs, h⟩ => ?_, reach_of_redex⟩
  rcases back_steps hs ⟨τ, pre_refl τ, h⟩ with h' | h'
  · exact absurd h' h₀
  · exact h'

/-- **Lemma B** [kernel] (R73 §1.1): some reduct of `t` contains `τ` unapplied ⇔ some reduct of `t` matches `Π(τ)`.
No hypothesis on `τ` (normality is not used). -/
theorem lemmaB {τ t : Tm} : Reach (UOcc τ) t ↔ Reach (Pi τ) t := by
  refine ⟨fun h => ?_, fun ⟨w, hs, h⟩ => ?_⟩
  · obtain ⟨w, hs, h⟩ := lemmaB_a.mp h
    exact ⟨w, hs, .inl h⟩
  · rcases h with h | h
    · exact reach_of_upre ⟨w, hs, h⟩
    · exact reach_of_redex ⟨w, hs, h⟩

-- ## 3. P(τ) is finite; computing it

/-- leaf count on `Tm`. -/
def lc : Tm → Nat
  | .app f x => lc f + lc x
  | _ => 1

theorem lc_pos : ∀ t : Tm, 1 ≤ lc t
  | .S => Nat.le_refl 1
  | .c _ => Nat.le_refl 1
  | .app f x => by have := lc_pos f; show 1 ≤ lc f + lc x; omega

/-- **an S-step never erases** [kernel]: the leaf count never decreases (`1 + |c| ≤ 2 |c|`). -/
theorem lc_step {u v : Tm} (h : GT.Step u v) : lc u ≤ lc v := by
  induction h with
  | S_red a b c =>
    have := lc_pos c
    show 1 + lc a + lc b + lc c ≤ lc a + lc c + (lc b + lc c)
    omega
  | appL _ ih => show _ + _ ≤ _ + _; omega
  | appR _ ih => show _ + _ ≤ _ + _; omega

theorem lc_steps {u v : Tm} (h : GT.Steps u v) : lc u ≤ lc v := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans (lc_step s) ih

/-- every element of `P(τ)` has at most `|τ|` leaves [kernel]. -/
theorem lc_pre {τ u : Tm} (h : Pre τ u) : lc u ≤ lc τ := lc_steps h

/-- all terms with at most `n` leaves (atoms `S`, `y`, junk). -/
def upTo : Nat → List Tm
  | 0 => []
  | n + 1 => [.S, .c true, .c false] ++ (upTo n).flatMap fun f => (upTo n).map fun x => .app f x

theorem mem_upTo : ∀ {n : Nat} {t : Tm}, 1 ≤ n → lc t ≤ n → t ∈ upTo n
  | 0, _, h, _ => absurd h (by decide)
  | n + 1, .S, _, _ => by simp [upTo]
  | n + 1, .c b, _, _ => by cases b <;> simp [upTo]
  | n + 1, .app f x, _, h => by
    have hf := lc_pos f
    have hx := lc_pos x
    have h' : lc f + lc x ≤ n + 1 := h
    have mf : f ∈ upTo n := mem_upTo (by omega) (by omega)
    have mx : x ∈ upTo n := mem_upTo (by omega) (by omega)
    simp only [upTo, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inr ⟨f, mf, x, mx, rfl⟩

/-- **`P(τ)` is finite** [kernel] (R73 §1.1): it lies in the finite list of terms with at most `|τ|` leaves. -/
theorem pre_finite (τ : Tm) : ∃ L : List Tm, ∀ u, Pre τ u → u ∈ L :=
  ⟨upTo (lc τ), fun _ h => mem_upTo (lc_pos _) (lc_pre h)⟩

/-- the root preimage of `(a c)(b c)`: `S a b c`. -/
def preRoot : Tm → Tm → List Tm
  | .app a c, .app b c' => if c = c' then [.app (.app (.app .S a) b) c] else []
  | _, _ => []

/-- **the one-step preimages** of a term. -/
def pre1 : Tm → List Tm
  | .app f x => preRoot f x ++ (pre1 f).map (fun f' => .app f' x) ++ (pre1 x).map (fun x' => .app f x')
  | _ => []

theorem step_of_mem_preRoot {f x u : Tm} (h : u ∈ preRoot f x) : GT.Step u (.app f x) := by
  match f, x, h with
  | .app a c, .app b c', h =>
    simp only [preRoot] at h
    split at h
    · subst_vars
      simp only [List.mem_singleton] at h
      subst h
      exact .S_red a b _
    · cases h

theorem step_of_mem_pre1 : ∀ {v u : Tm}, u ∈ pre1 v → GT.Step u v
  | .S, _, h => by cases h
  | .c _, _, h => by cases h
  | .app f x, u, h => by
    simp only [pre1, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨f', hf, rfl⟩) | ⟨x', hx, rfl⟩
    · exact step_of_mem_preRoot h
    · exact .appL (step_of_mem_pre1 hf)
    · exact .appR (step_of_mem_pre1 hx)

theorem mem_pre1_of_step {u v : Tm} (h : GT.Step u v) : u ∈ pre1 v := by
  induction h with
  | S_red a b c => simp [pre1, preRoot]
  | appL _ ih => simp only [pre1, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, ih, rfl⟩)
  | appR _ ih => simp only [pre1, List.mem_append, List.mem_map]; exact .inr ⟨_, ih, rfl⟩

/-- `pre1` is exactly the set of one-step preimages [kernel]. -/
theorem mem_pre1 {u v : Tm} : u ∈ pre1 v ↔ GT.Step u v := ⟨step_of_mem_pre1, mem_pre1_of_step⟩

/-- breadth-first closure under `pre1` (fuel-bounded). -/
def bfs : Nat → List Tm → List Tm → List Tm
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, x :: todo =>
    let new := ((pre1 x).filter fun p => !seen.contains p).eraseDups
    bfs n (seen ++ new) (todo ++ new)

/-- **`Pre*(τ)` computed** (BFS from `τ`). -/
def preStar (τ : Tm) : List Tm := bfs 1000 [τ] [τ]

/-- every element is `τ` or a one-step preimage of an earlier element. -/
def chainOK (τ : Tm) : List Tm → List Tm → Bool
  | _, [] => true
  | acc, x :: xs => (x == τ || acc.any fun y => (pre1 y).contains x) && chainOK τ (acc ++ [x]) xs

/-- the list is closed under one-step preimages. -/
def closedOK (L : List Tm) : Bool := L.all fun x => (pre1 x).all fun p => L.contains p

/-- the check that `L` is exactly `P(τ)`. -/
def preOK (τ : Tm) (L : List Tm) : Bool := L.contains τ && chainOK τ [] L && closedOK L

theorem pre_of_chainOK {τ : Tm} : ∀ {acc L : List Tm}, chainOK τ acc L = true → (∀ y ∈ acc, Pre τ y) →
    ∀ x ∈ L, Pre τ x
  | _, [], _, _, _, h => by cases h
  | acc, x :: xs, h, ha, z, hz => by
    simp only [chainOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨hx, hr⟩ := h
    have px : Pre τ x := by
      rcases hx with rfl | ⟨y, hy, hm⟩
      · exact pre_refl _
      · exact pre_back (step_of_mem_pre1 hm) (ha y hy)
    have hacc : ∀ y ∈ acc ++ [x], Pre τ y := by
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ha y hy
      · exact px
    rcases List.mem_cons.mp hz with rfl | hz
    · exact px
    · exact pre_of_chainOK hr hacc z hz

/-- **a checked list is exactly `P(τ)`** [kernel]. -/
theorem pre_iff_of_preOK {τ : Tm} {L : List Tm} (h : preOK τ L = true) (u : Tm) : Pre τ u ↔ u ∈ L := by
  simp only [preOK, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hτ, hc⟩, hcl⟩ := h
  refine ⟨fun hu => ?_, fun hu => pre_of_chainOK hc (fun _ h => by cases h) u hu⟩
  simp only [closedOK, List.all_eq_true, List.contains_iff_mem] at hcl
  induction hu with
  | refl => exact hτ
  | tail s _ ih => exact hcl _ (ih hτ hc) _ (mem_pre1_of_step s)

/-- the eight P1–P4 sides as `Tm`. -/
def sides : List Tm := [ofT twin₁, ofT twin₂, ofT twinP2₁, ofT twinP2₂, ofT twinP3₁, ofT twinP3₂, ofT twinP4₁,
  ofT twinP4₂]

/-- **`preStar` is exactly `P(τ)` at the eight sides** [kernel]. -/
theorem preOK_sides : sides.all (fun τ => preOK τ (preStar τ)) = true := by decide +kernel

theorem pre_iff_sides {τ : Tm} (hτ : τ ∈ sides) (u : Tm) : Pre τ u ↔ u ∈ preStar τ := by
  have h := preOK_sides
  simp only [List.all_eq_true] at h
  exact pre_iff_of_preOK (h τ hτ) u

/-- **`|P(τ)|` at the eight sides** [kernel] (R73 §1.2): 1, 3, 1, 4, 2, 5, 1, 2. -/
theorem preStar_card : sides.map (fun τ => (preStar τ).length) = [1, 3, 1, 4, 2, 5, 1, 2] := by decide +kernel

/-- `w` is of the form `S A′ B′`. -/
def isSAB : Tm → Bool
  | .app (.app .S _) _ => true
  | _ => false

/-- **every element of `P(τ)` is `S A′ B′`** at the eight sides [kernel] (R73 §1.2). -/
theorem preStar_shape : sides.all (fun τ => (preStar τ).all isSAB) = true := by decide +kernel

-- ## 4. Transfer to K-free `Term`s

theorem targ_ofT {X : Term} : ∀ {t : Term}, ArgIn X t → TArgIn (ofT X) (ofT t) := by
  intro t h
  induction h with
  | here f => exact .here _
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- a `GT` step of `ofT t` is the image of a `Term` step of `t`. -/
theorem step_ofT_inv : ∀ {t : Term} {w : Tm}, GT.Step (ofT t) w → ∃ u, t ⟶ u ∧ ofT u = w
  | .S, w, h => by
    have h' : GT.Step (GT.S : Tm) w := h
    cases h'
  | .K, w, h => by
    have h' : GT.Step (GT.c false : Tm) w := h
    cases h'
  | .app f x, w, h => by
    have h' : GT.Step (GT.app (ofT f) (ofT x)) w := h
    generalize eF : ofT f = F at h'
    generalize eA : ofT x = A at h'
    cases h' with
    | S_red a b c =>
      obtain ⟨g, b', rfl, eg, eb⟩ := TwinPP.ofT_eq_app eF
      obtain ⟨h₀, a', rfl, eh, ea⟩ := TwinPP.ofT_eq_app eg
      obtain rfl := TwinPP.ofT_eq_S eh
      subst ea eb eA
      exact ⟨_, Step.S_red a' b' x, rfl⟩
    | appL s =>
      subst eF eA
      obtain ⟨u, hu, e⟩ := step_ofT_inv s
      exact ⟨_, Step.appL hu, by rw [← e]; rfl⟩
    | appR s =>
      subst eF eA
      obtain ⟨u, hu, e⟩ := step_ofT_inv s
      exact ⟨_, Step.appR hu, by rw [← e]; rfl⟩

theorem steps_ofT_inv {t : Term} {w : Tm} (h : GT.Steps (ofT t) w) : ∃ u, t ⟶* u ∧ ofT u = w := by
  generalize e : ofT t = t' at h
  induction h generalizing t with
  | refl => exact ⟨t, .refl _, e⟩
  | tail s _ ih =>
    subst e
    obtain ⟨u, hu, rfl⟩ := step_ofT_inv s
    obtain ⟨u', hu', e'⟩ := ih rfl
    exact ⟨u', .tail hu hu', e'⟩

theorem uocc_ofT_iff {τ u : Term} : UOcc (ofT τ) (ofT u) ↔ ArgOcc τ u := by
  constructor
  · rintro (e | h)
    · exact .inl (TwinPP.ofT_inj e)
    · exact .inr (TwinPStar.argIn_of_ofT h)
  · rintro (rfl | h)
    · exact .inl rfl
    · exact .inr (targ_ofT h)

/-- the `Term` question as a `Tm` question, for K-free `t` [kernel]. -/
theorem reach_term_iff {τ t : Term} (hk : KFree t) :
    (∃ u, t ⟶* u ∧ ArgOcc τ u) ↔ Reach (UOcc (ofT τ)) (ofT t) := by
  constructor
  · rintro ⟨u, hs, h⟩
    exact ⟨ofT u, TwinPP.ofT_steps hs hk, uocc_ofT_iff.mpr h⟩
  · rintro ⟨w, hs, h⟩
    obtain ⟨u, hu, rfl⟩ := steps_ofT_inv hs
    exact ⟨u, hu, uocc_ofT_iff.mp h⟩

/-- **Lemma B, `Term` form** [kernel]: for K-free `t`, some reduct of `t` contains `τ` unapplied ⇔ some reduct of
`ofT t` matches `Π(ofT τ)`. -/
theorem lemmaB_term {τ t : Term} (hk : KFree t) :
    (∃ u, t ⟶* u ∧ ArgOcc τ u) ↔ Reach (Pi (ofT τ)) (ofT t) :=
  (reach_term_iff hk).trans lemmaB

/-- `H₁` on `Tm` [kernel]. -/
theorem h1_iff_tm {C₀ : GT Nat} {τ₁ τ₂ : Term} (k₂ : KFree τ₂) :
    H₁ C₀ τ₁ τ₂ ↔ ¬ Reach (UOcc (ofT τ₁)) (sub (ofT τ₂) (toY C₀)) := by
  rw [← TwinPP.ofT_fill, ← reach_term_iff (TwinPP.kfree_fill k₂ _)]
  exact ⟨fun h ⟨u, hs, ho⟩ => h u hs ho, fun h u hs ho => h ⟨u, hs, ho⟩⟩

/-- **`H₁` is the avoidance of `Π(τ¹)`** [kernel] (R73 §0, Lemma B): no reduct of the pure filling `C[τ²]` matches
`Π(τ¹)`. -/
theorem h1_iff_pi {C₀ : GT Nat} {τ₁ τ₂ : Term} (k₂ : KFree τ₂) :
    H₁ C₀ τ₁ τ₂ ↔ ¬ Reach (Pi (ofT τ₁)) (sub (ofT τ₂) (toY C₀)) :=
  (h1_iff_tm k₂).trans (not_congr lemmaB)

-- ## 5. Lemma L₀: the two-rule system R_y

/-- **one `R_y` step**: the S-rule, or the y-rule `y a → A a (B a)` (`τ² = S A B`), anywhere. -/
inductive StepY (A B : Tm) : Tm → Tm → Prop
  | S_red (a b c : Tm) : StepY A B (.app (.app (.app .S a) b) c) (.app (.app a c) (.app b c))
  | y_red (a : Tm) : StepY A B (.app (.c true) a) (.app (.app A a) (.app B a))
  | appL {f f' x : Tm} : StepY A B f f' → StepY A B (.app f x) (.app f' x)
  | appR {f x x' : Tm} : StepY A B x x' → StepY A B (.app f x) (.app f x')

/-- zero or more `R_y` steps. -/
inductive StepsY (A B : Tm) : Tm → Tm → Prop
  | refl (t : Tm) : StepsY A B t t
  | tail {t u v : Tm} : StepY A B t u → StepsY A B u v → StepsY A B t v

/-- `S A B`. -/
abbrev sab (A B : Tm) : Tm := .app (.app .S A) B

theorem sub_app (X f a : Tm) : sub X (.app f a) = .app (sub X f) (sub X a) := rfl

/-- an `R_y` step maps to an S-step under `y := S A B` [kernel]. -/
theorem step_of_stepY {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {v v' : Tm} (h : StepY A B v v') :
    GT.Step (sub (sab A B) v) (sub (sab A B) v') := by
  induction h with
  | S_red a b c => exact .S_red _ _ _
  | y_red a =>
    simp only [sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
    exact .S_red _ _ _
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- **every S-step of `v[y := S A B]` is the image of an `R_y` step of `v`** [kernel] (R73 §1.3, the proof of L₀:
a redex cannot lie inside a normal copy, and a redex headed in a copy is the copy applied, `y c`). -/
theorem stepY_of_step {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B)) :
    ∀ {v w : Tm}, GT.Step (sub (sab A B) v) w → ∃ v', StepY A B v v' ∧ sub (sab A B) v' = w
  | .S, w, h => by
    have h' : GT.Step (GT.S : Tm) w := h
    cases h'
  | .c true, w, h => absurd h (hn w)
  | .c false, w, h => by
    have h' : GT.Step (GT.c false : Tm) w := h
    cases h'
  | .app f a, w, h => by
    have h' : GT.Step (GT.app (sub (sab A B) f) (sub (sab A B) a)) w := h
    generalize eF : sub (sab A B) f = F at h'
    generalize eA : sub (sab A B) a = Aa at h'
    cases h' with
    | S_red p q r =>
      subst eA
      by_cases hf : f = .c true
      · subst hf
        have e : sab A B = .app (.app .S p) q := eF
        injection e with e₁ e₂
        injection e₁ with _ e₃
        subst e₂ e₃
        refine ⟨_, .y_red a, ?_⟩
        simp only [sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
      · obtain ⟨g, b', rfl, eg, rfl⟩ := TwinPP.sub_eq_app hf eF
        by_cases hg : g = .c true
        · subst hg
          have e : sab A B = .app .S p := eg
          injection e with e₁ _
          cases e₁
        · obtain ⟨h₀, a', rfl, eh, rfl⟩ := TwinPP.sub_eq_app hg eg
          by_cases hh : h₀ = .c true
          · subst hh
            have e : sab A B = .S := eh
            cases e
          · obtain rfl := TwinPP.sub_eq_S hh eh
            exact ⟨_, .S_red a' b' a, rfl⟩
    | appL s =>
      subst eF eA
      obtain ⟨f', hs, e⟩ := stepY_of_step hA hB hn s
      exact ⟨_, .appL hs, by rw [sub_app, e]⟩
    | appR s =>
      subst eF eA
      obtain ⟨a', hs, e⟩ := stepY_of_step hA hB hn s
      exact ⟨_, .appR hs, by rw [sub_app, e]⟩

/-- **Lemma L₀** [kernel] (R73 §1.3): for `τ² = S A B` normal and y-free, the reducts of `v[y := τ²]` are exactly
the images under `y := τ²` of the `R_y`-reducts of `v`. -/
theorem lemmaL0 {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    (v w : Tm) : GT.Steps (sub (sab A B) v) w ↔ ∃ v', StepsY A B v v' ∧ sub (sab A B) v' = w := by
  constructor
  · intro h
    generalize e : sub (sab A B) v = t at h
    induction h generalizing v with
    | refl => exact ⟨v, .refl _, e⟩
    | tail s _ ih =>
      subst e
      obtain ⟨v₁, h₁, rfl⟩ := stepY_of_step hA hB hn s
      obtain ⟨v', h', e'⟩ := ih v₁ rfl
      exact ⟨v', .tail h₁ h', e'⟩
  · rintro ⟨v', h, rfl⟩
    induction h with
    | refl => exact .refl _
    | tail s _ ih => exact .tail (step_of_stepY hA hB s) ih

/-- the side data: `ofT τ = S A B` with `A`, `B` y-free and `S A B` normal. -/
theorem side_data {τ : Term} {A B : Tm} (hn : NormalForm τ) (e : ofT τ = sab A B) :
    hasY A = false ∧ hasY B = false ∧ TwinKappa.Free.Normal (sab A B) := by
  have hy := TwinPP.hasY_ofT τ
  rw [e] at hy
  have hy' : ((false || hasY A) || hasY B) = false := hy
  simp only [Bool.false_or, Bool.or_eq_false_iff] at hy'
  exact ⟨hy'.1, hy'.2, e ▸ TwinPP.normal_ofT hn⟩

/-- **Lemma L₀, `Term` form** [kernel]: for a K-free normal `τ²` with `ofT τ² = S A B`, the reducts of `C[τ²]` are
exactly the images of the `R_y`-reducts of `C[y]`. -/
theorem lemmaL0_term {C₀ : GT Nat} {τ : Term} {A B : Tm} (hk : KFree τ) (hn : NormalForm τ) (e : ofT τ = sab A B)
    (w : Tm) : (∃ u, fill (TwinEQ.toCtx C₀) τ ⟶* u ∧ ofT u = w) ↔ ∃ v, StepsY A B (toY C₀) v ∧ sub (ofT τ) v = w := by
  obtain ⟨hA, hB, hN⟩ := side_data hn e
  rw [e, ← lemmaL0 hA hB hN, ← e, ← TwinPP.ofT_fill]
  constructor
  · rintro ⟨u, hs, rfl⟩
    exact TwinPP.ofT_steps hs (TwinPP.kfree_fill hk _)
  · exact steps_ofT_inv

-- ## 6. Corollary B1, TF and Proposition F*

/-- **Corollary B1** [kernel] (R73 §1.3): `H₁` ⇔ no `R_y`-reduct `v` of `C[y]` (y-rule for `τ² = S A B`) has
`Π(τ¹)` in `v[y := τ²]`. -/
theorem corB1 {C₀ : GT Nat} {τ₁ τ₂ : Term} {A B : Tm} (k₂ : KFree τ₂) (n₂ : NormalForm τ₂) (e : ofT τ₂ = sab A B) :
    H₁ C₀ τ₁ τ₂ ↔ ¬ ∃ v, StepsY A B (toY C₀) v ∧ Pi (ofT τ₁) (sub (ofT τ₂) v) := by
  obtain ⟨hA, hB, hN⟩ := side_data n₂ e
  rw [h1_iff_pi k₂]
  refine not_congr ⟨fun ⟨w, hs, hp⟩ => ?_, fun ⟨v, hv, hp⟩ => ?_⟩
  · rw [e] at hs ⊢
    obtain ⟨v, hv, rfl⟩ := (lemmaL0 hA hB hN _ _).mp hs
    exact ⟨v, hv, hp⟩
  · refine ⟨_, ?_, hp⟩
    rw [e]
    exact (lemmaL0 hA hB hN _ _).mpr ⟨v, hv, rfl⟩

theorem targ_gsub {X : Tm} : ∀ {w : Tm}, TArgIn X w → GSub X w := by
  intro w h
  induction h with
  | here f => exact .right (.refl _)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- a y-free `X` that does not contain `Y`: `v[y := Y] = X` forces `v = X`. -/
theorem eq_of_sub_eq {X Y v : Tm} (hXY : ¬ GSub Y X) (h : sub Y v = X) : v = X := by
  cases hv : hasY v
  · rw [TwinPP.sub_of_hasY hv] at h; exact h
  · exact absurd (h ▸ TwinPP.gsub_sub Y hv) hXY

theorem targ_sub_of {X Y : Tm} (hy : hasY X = false) : ∀ {v : Tm}, TArgIn X v → TArgIn X (sub Y v) := by
  intro v h
  induction h with
  | here f => rw [sub_app, TwinPP.sub_of_hasY hy]; exact .here _
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem targ_of_sub {X Y : Tm} (h₁ : ¬ GSub X Y) (h₂ : ¬ GSub Y X) : ∀ {v : Tm}, TArgIn X (sub Y v) → TArgIn X v
  | .S, h => by cases h
  | .c true, h => absurd (targ_gsub h) h₁
  | .c false, h => by cases h
  | .app f a, h => by
    rw [sub_app] at h
    generalize eF : sub Y f = F at h
    generalize eA : sub Y a = Aa at h
    cases h with
    | here => exact eq_of_sub_eq h₂ eA ▸ .here f
    | left h => subst eF; exact .left (targ_of_sub h₁ h₂ h)
    | right h => subst eA; exact .right (targ_of_sub h₁ h₂ h)

/-- **unapplied occurrences pass through `y := Y`** [kernel] (R73 §1.3, "the pieces must be y-free"): for y-free
`X` with neither of `X`, `Y` a subterm of the other, `X` is unapplied in `v[y := Y]` ⇔ it is unapplied in `v`. -/
theorem uocc_sub_iff {X Y v : Tm} (hy : hasY X = false) (h₁ : ¬ GSub X Y) (h₂ : ¬ GSub Y X) :
    UOcc X (sub Y v) ↔ UOcc X v := by
  constructor
  · rintro (e | h)
    · exact .inl (eq_of_sub_eq h₂ e)
    · exact .inr (targ_of_sub h₁ h₂ h)
  · rintro (rfl | h)
    · exact .inl (TwinPP.sub_of_hasY hy)
    · exact .inr (targ_sub_of hy h)

/-- **Corollary B1, non-nesting form** [kernel]: if neither side is a subterm of the other, `H₁` ⇔ no `R_y`-reduct of
`C[y]` has `τ¹` unapplied. -/
theorem corB1_nest {C₀ : GT Nat} {τ₁ τ₂ : Term} {A B : Tm} (k₂ : KFree τ₂) (n₂ : NormalForm τ₂)
    (e : ofT τ₂ = sab A B) (h₁ : ¬ GSub (ofT τ₁) (ofT τ₂)) (h₂ : ¬ GSub (ofT τ₂) (ofT τ₁)) :
    H₁ C₀ τ₁ τ₂ ↔ ¬ ∃ v, StepsY A B (toY C₀) v ∧ UOcc (ofT τ₁) v := by
  obtain ⟨hA, hB, hN⟩ := side_data n₂ e
  rw [h1_iff_tm k₂]
  refine not_congr ⟨fun ⟨w, hs, hp⟩ => ?_, fun ⟨v, hv, hp⟩ => ?_⟩
  · rw [e] at hs h₁ h₂
    obtain ⟨v, hv, rfl⟩ := (lemmaL0 hA hB hN _ _).mp hs
    exact ⟨v, hv, (uocc_sub_iff (TwinPP.hasY_ofT τ₁) h₁ h₂).mp hp⟩
  · rw [e] at h₁ h₂ ⊢
    exact ⟨_, (lemmaL0 hA hB hN _ _).mpr ⟨v, hv, rfl⟩, (uocc_sub_iff (TwinPP.hasY_ofT τ₁) h₁ h₂).mpr hp⟩

/-- **TF for a side** (R72): no S-reduct of `C[y]` (y inert) has `τ` unapplied. -/
def TF (C₀ : GT Nat) (τ : Term) : Prop := ¬ Reach (UOcc (ofT τ)) (toY C₀)

/-- **TF is pattern avoidance** [kernel] (R73 §1.3, Lemma B with the inert atom `y`). -/
theorem tf_iff_pi {C₀ : GT Nat} {τ : Term} : TF C₀ τ ↔ ¬ Reach (Pi (ofT τ)) (toY C₀) := not_congr lemmaB

theorem step_sub (Y : Tm) {v v' : Tm} (h : GT.Step v v') : GT.Step (sub Y v) (sub Y v') := by
  induction h with
  | S_red a b c => exact .S_red _ _ _
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem steps_sub (Y : Tm) {v v' : Tm} (h : GT.Steps v v') : GT.Steps (sub Y v) (sub Y v') := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (step_sub Y s) ih

/-- **TF is the y-rule-free half of H** [kernel] (R73 §1.3): `H₁ ⇒ TF₁`. -/
theorem tf_of_h1 {C₀ : GT Nat} {τ₁ τ₂ : Term} (k₂ : KFree τ₂) (h : H₁ C₀ τ₁ τ₂) : TF C₀ τ₁ := by
  rw [h1_iff_tm k₂] at h
  rintro ⟨v, hs, hp⟩
  refine h ⟨_, steps_sub _ hs, ?_⟩
  rcases hp with rfl | hp
  · exact .inl (TwinPP.sub_of_hasY (TwinPP.hasY_ofT τ₁))
  · exact .inr (targ_sub_of (TwinPP.hasY_ofT τ₁) hp)

/-- **frozen**: `y` is never applied in an S-reduct of `C[y]` (no y-rule step can ever fire). -/
def Frozen (C₀ : GT Nat) : Prop := ∀ v, GT.Steps (toY C₀) v → ∀ a, ¬ GSub (.app (.c true) a) v

theorem stepY_cases {A B : Tm} {u u' : Tm} (h : StepY A B u u') :
    GT.Step u u' ∨ ∃ a, GSub (.app (.c true) a) u := by
  induction h with
  | S_red a b c => exact .inl (.S_red a b c)
  | y_red a => exact .inr ⟨a, .refl _⟩
  | appL _ ih =>
    rcases ih with s | ⟨a, g⟩
    · exact .inl (.appL s)
    · exact .inr ⟨a, .left g⟩
  | appR _ ih =>
    rcases ih with s | ⟨a, g⟩
    · exact .inl (.appR s)
    · exact .inr ⟨a, .right g⟩

/-- in a frozen context every `R_y`-reduct of `C[y]` is an S-reduct. -/
theorem steps_of_frozen {C₀ : GT Nat} {A B : Tm} (hf : Frozen C₀) {t v : Tm} (ht : GT.Steps (toY C₀) t)
    (h : StepsY A B t v) : GT.Steps (toY C₀) v := by
  induction h with
  | refl => exact ht
  | tail s _ ih =>
    rcases stepY_cases s with s' | ⟨a, g⟩
    · exact ih (ht.trans (.single s'))
    · exact absurd g (hf _ ht a)

/-- **Proposition F\*** [kernel] (R73 §1.3, in two lines): in a frozen context with non-nesting sides, `TF₁ ⇒ H₁`
(and `H₁ ⇒ TF₁` always, `tf_of_h1`). -/
theorem propFStar {C₀ : GT Nat} {τ₁ τ₂ : Term} {A B : Tm} (k₂ : KFree τ₂) (n₂ : NormalForm τ₂)
    (e : ofT τ₂ = sab A B) (h₁ : ¬ GSub (ofT τ₁) (ofT τ₂)) (h₂ : ¬ GSub (ofT τ₂) (ofT τ₁)) (hf : Frozen C₀)
    (htf : TF C₀ τ₁) : H₁ C₀ τ₁ τ₂ :=
  (corB1_nest k₂ n₂ e h₁ h₂).mpr fun ⟨v, hv, hp⟩ => htf ⟨v, steps_of_frozen hf (.refl _) hv, hp⟩

-- ## 7. Π(τ) as a Boolean pattern at the eight sides

/-- `TArgIn` as a Boolean. -/
def targB (X : Tm) : Tm → Bool
  | .app f x => (x == X) || targB X f || targB X x
  | _ => false

theorem targB_iff {X : Tm} : ∀ {w : Tm}, targB X w = true ↔ TArgIn X w
  | .S => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .c _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .app f x => by
    simp only [targB, Bool.or_eq_true, beq_iff_eq, targB_iff]
    constructor
    · rintro ((rfl | h) | h)
      · exact .here f
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | here => exact .inl (.inl rfl)
      | left h => exact .inl (.inr h)
      | right h => exact .inr h

/-- some element of `L` unapplied in `w`. -/
def upreB (L : List Tm) (w : Tm) : Bool := L.any fun u => (w == u) || targB u w

/-- the root of `w` is a redex `S a b c` with `b c ∈ L`. -/
def redexRootB (L : List Tm) : Tm → Bool
  | .app (.app (.app .S _) b) c => L.contains (.app b c)
  | _ => false

/-- some subterm of `w` is a redex `S a b c` with `b c ∈ L`. -/
def redexB (L : List Tm) : Tm → Bool
  | .app f x => redexRootB L (.app f x) || redexB L f || redexB L x
  | _ => false

theorem redexRootB_iff {L : List Tm} {w : Tm} :
    redexRootB L w = true ↔ ∃ a b c, w = .app (.app (.app .S a) b) c ∧ .app b c ∈ L := by
  constructor
  · intro h
    match w, h with
    | .app (.app (.app .S a) b) c, h => exact ⟨a, b, c, rfl, List.contains_iff_mem.mp h⟩
  · rintro ⟨a, b, c, rfl, h⟩
    exact List.contains_iff_mem.mpr h

theorem redexB_iff {L : List Tm} : ∀ {w : Tm},
    redexB L w = true ↔ ∃ a b c, GSub (.app (.app (.app .S a) b) c) w ∧ .app b c ∈ L
  | .S => ⟨fun h => (by cases h), fun ⟨_, _, _, g, _⟩ => (by cases g)⟩
  | .c _ => ⟨fun h => (by cases h), fun ⟨_, _, _, g, _⟩ => (by cases g)⟩
  | .app f x => by
    simp only [redexB, Bool.or_eq_true, redexRootB_iff, redexB_iff]
    constructor
    · rintro ((⟨a, b, c, e, h⟩ | ⟨a, b, c, g, h⟩) | ⟨a, b, c, g, h⟩)
      · exact ⟨a, b, c, e ▸ .refl _, h⟩
      · exact ⟨a, b, c, .left g, h⟩
      · exact ⟨a, b, c, .right g, h⟩
    · rintro ⟨a, b, c, g, h⟩
      rcases TwinPP.GSub.app_inv g with e | g | g
      · exact .inl (.inl ⟨a, b, c, e.symm, h⟩)
      · exact .inl (.inr ⟨a, b, c, g, h⟩)
      · exact .inr ⟨a, b, c, g, h⟩

/-- **`Π` as a Boolean pattern**: an element of `L` unapplied, or a redex `S a b c` with `b c ∈ L`. -/
def piB (L : List Tm) (w : Tm) : Bool := upreB L w || redexB L w

/-- **`Π(τ)` is decidable from the finite list `P(τ)`** [kernel]: whenever `L` is exactly `P(τ)`. -/
theorem pi_iff_piB {τ : Tm} {L : List Tm} (hL : ∀ u, Pre τ u ↔ u ∈ L) (w : Tm) : Pi τ w ↔ piB L w = true := by
  simp only [Pi, piB, Bool.or_eq_true, UPre, RedexPat, upreB, List.any_eq_true, beq_iff_eq, targB_iff, redexB_iff,
    hL, UOcc]

/-- **at the eight P1–P4 sides `Π(τ)` is the Boolean pattern of the computed `P(τ)`** [kernel] (R73 §1.2: 1–5
elements `S A′ B′`, so 1–5 unapplied terms and 1–5 redex shapes `S _ (S A′) B′`). -/
theorem pi_iff_sides {τ : Tm} (hτ : τ ∈ sides) (w : Tm) : Pi τ w ↔ piB (preStar τ) w = true :=
  pi_iff_piB (pre_iff_sides hτ) w

/-- **H₁ at a side as avoidance of a decidable pattern** [kernel]: no reduct of the pure filling `C[τ²]` passes
`piB (preStar τ¹)`. -/
theorem h1_iff_piB {C₀ : GT Nat} {τ₁ τ₂ : Term} (k₂ : KFree τ₂) (hτ : ofT τ₁ ∈ sides) :
    H₁ C₀ τ₁ τ₂ ↔ ∀ w, GT.Steps (sub (ofT τ₂) (toY C₀)) w → piB (preStar (ofT τ₁)) w = false := by
  rw [h1_iff_pi k₂]
  constructor
  · intro h w hs
    cases hb : piB (preStar (ofT τ₁)) w
    · rfl
    · exact absurd ⟨w, hs, (pi_iff_sides hτ w).mpr hb⟩ h
  · rintro h ⟨w, hs, hp⟩
    rw [pi_iff_sides hτ, h w hs] at hp
    cases hp

/-- **no element of `P(τ_s)` contains the other side, and none is a subterm of it** [kernel] (R73 §1.2, the two
subterm checks behind Corollary B1), as Booleans on the four pairs. -/
def gsubB (X : Tm) : Tm → Bool
  | .app f x => (.app f x == X) || gsubB X f || gsubB X x
  | w => w == X

theorem gsubB_iff {X : Tm} : ∀ {w : Tm}, gsubB X w = true ↔ GSub X w
  | .S => by
    simp only [gsubB, beq_iff_eq]
    exact ⟨fun h => h ▸ .refl _, fun h => by cases h; rfl⟩
  | .c b => by
    simp only [gsubB, beq_iff_eq]
    exact ⟨fun h => h ▸ .refl _, fun h => by cases h; rfl⟩
  | .app f x => by
    simp only [gsubB, Bool.or_eq_true, beq_iff_eq, gsubB_iff]
    constructor
    · rintro ((h | h) | h)
      · exact h ▸ .refl _
      · exact .left h
      · exact .right h
    · intro h
      rcases TwinPP.GSub.app_inv h with e | h | h
      · exact .inl (.inl e.symm)
      · exact .inl (.inr h)
      · exact .inr h

/-- the four pairs as `Tm`. -/
def pairs : List (Tm × Tm) := [(ofT twin₁, ofT twin₂), (ofT twinP2₁, ofT twinP2₂), (ofT twinP3₁, ofT twinP3₂),
  (ofT twinP4₁, ofT twinP4₂)]

/-- the §1.2 checks on one ordered pair `(τ, τ')`: no element of `P(τ)` contains `τ'` or is a subterm of `τ'`. -/
def sepOK (τ τ' : Tm) : Bool := (preStar τ).all fun u => !gsubB τ' u && !gsubB u τ'

/-- **the §1.2 subterm checks hold for all eight sides** [kernel]. -/
theorem sepOK_pairs : pairs.all (fun p => sepOK p.1 p.2 && sepOK p.2 p.1) = true := by decide +kernel

/-- **non-nesting at P1** [kernel]: neither side is a subterm of the other (the hypothesis of `corB1_nest`,
`propFStar`). -/
theorem nn_P1 : ¬ GSub (ofT twin₁) (ofT twin₂) ∧ ¬ GSub (ofT twin₂) (ofT twin₁) := by
  constructor <;> intro h <;> have := gsubB_iff.mpr h <;> revert this <;> decide +kernel

/-- **non-nesting at P2** [kernel]. -/
theorem nn_P2 : ¬ GSub (ofT twinP2₁) (ofT twinP2₂) ∧ ¬ GSub (ofT twinP2₂) (ofT twinP2₁) := by
  constructor <;> intro h <;> have := gsubB_iff.mpr h <;> revert this <;> decide +kernel

/-- **non-nesting at P3** [kernel]. -/
theorem nn_P3 : ¬ GSub (ofT twinP3₁) (ofT twinP3₂) ∧ ¬ GSub (ofT twinP3₂) (ofT twinP3₁) := by
  constructor <;> intro h <;> have := gsubB_iff.mpr h <;> revert this <;> decide +kernel

/-- **non-nesting at P4** [kernel]. -/
theorem nn_P4 : ¬ GSub (ofT twinP4₁) (ofT twinP4₂) ∧ ¬ GSub (ofT twinP4₂) (ofT twinP4₁) := by
  constructor <;> intro h <;> have := gsubB_iff.mpr h <;> revert this <;> decide +kernel

-- ## 8. Control: Lemma B (b) on a term without the side

theorem upre_iff_upreB {τ : Tm} {L : List Tm} (hL : ∀ u, Pre τ u ↔ u ∈ L) (w : Tm) :
    UPre τ w ↔ upreB L w = true := by
  simp only [UPre, upreB, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, targB_iff, hL, UOcc]

/-- `S S (S A) B` with `τ¹ = S A B` (P1): no element of `P(τ¹)` unapplied, but the redex `S S (S A) B` has
`b c = τ¹`. -/
def ctlW : Tm := .app (.app (.app .S .S) (.app .S (ofT (.app (.app .S (.app .S .S)) .S)))) (ofT (.app (.app .S .S) .S))

/-- **control: Lemma B (b) is not vacuous** [kernel]: `S S (S A) B` (`τ¹ = S A B` of P1) has no element of
`P(τ¹)` unapplied, matches `Π(τ¹)` by the redex shape, and one step later shows `τ¹` as an argument. -/
theorem ctl_lemmaB_b : ¬ UPre (ofT twin₁) ctlW ∧ RedexPat (ofT twin₁) ctlW ∧ Reach (UOcc (ofT twin₁)) ctlW := by
  have hτ : ofT twin₁ ∈ sides := by simp [sides]
  refine ⟨fun h => ?_, ⟨_, _, _, .refl _, pre_refl _⟩, ⟨_, .single (.S_red _ _ _), .inr (.here _)⟩⟩
  rw [upre_iff_upreB (pre_iff_sides hτ)] at h
  revert h
  decide +kernel

end TwinLemmaB
