import CombinatorCalculusPlayground.Universality.Nest
import CombinatorCalculusPlayground.Universality.HeadNorm

/-!
# Stage 554: C92 in the kernel — no closed S-term has infinitary normal form T∞ (= S T∞ T∞)

Pinned from the Stage 552 (R82) prototype `probes/prototypes/stage552/lean/C92.lean` and the reviewer's controls
(`review_r82/r82rev/C92_copy.lean`), and tied to the kernel's terms (R82 review n1).

**Marked terms.** The proof runs on hole-free marked terms (`Ctx`, `Twins.lean`; a hole is a fresh inert atom used
only inside the proofs) with head steps `Nest.HStep` (`Nest.lean`). `T∞`-ness is a coinductive hypothesis
(`TinfClass T`): every member of `T` is hole-free and head-reduces to `S p q` with `p, q` again members.
`no_Tinf`: every such `T` is empty. Proof (R82 §1): (Div) a member applied to arguments never reaches an arity-2
S-hnf; (Lemma L, `TinfClass.lemmaL`) if a member `L` is the last argument of a term on the head path of `N` (hnf
`S p q`) then `p = L` or `q = L` (nest monotonicity, `Nest.CStep.nestLe`); (comb, `TinfClass.comb`) at a non-literal
node `q = B^k (S P) p` literally with `P` a member; (chain) the last arguments along the head path climb the right
spine of `q`; hence `P` is a proper subterm of `N`. Size descent.

**Kernel terms.** `ofTerm` reads a `Term` as a marked term (`K ↦ □`; a K-free term is hole-free) and maps head steps
to head steps (`HeadStep.ofTerm`). Two kernel statements:
* `no_Tinf_head` — no predicate on K-free `Term`s closed under head reduction to `S p q` (`HeadSteps`,
  `SelfPrefix.lean`) with `p, q` members (`HeadTinf`) is inhabited;
* `no_Tinf_conv` — the same with arbitrary reduction `t ⟶* S p q` (`ConvTinf`), via head normalisation
  (`headSteps_of_hnf`, `HeadNorm.lean`), hnf-arity invariance (`hnf2_of_joinable`) and confluence: the class is
  saturated under convertibility and becomes a `HeadTinf`.
`finite_depth_term`: every K-free term has a finite complete-T∞ depth (`KTD`, head reduction).

**Controls** (reviewer's, R82 §8): `gfp_is_class` (the ∀-depth set is a `TinfClass`: the hypothesis is the gfp),
`finite_depth`, `champ_TD5` (R81's 16-leaf champion has a complete T∞ prefix of depth 5: the approximants are
inhabited), `champ_not_tdc6`, `champT_KTD5` (the same champion as a kernel `Term` has `KTD` depth 5: the kernel-term
approximants are inhabited, Stage 554 review m1), `XClass_inhabited` (with an Ω-like step `□ ⟶ S □ □` the same coinductive shape IS
inhabited: emptiness is not an artefact of the definition). Consistency witnesses of the three hypothesis structures:
`TinfClass.witness`, `HeadTinf.witness`, `ConvTinf.witness` (the empty predicate; the theorems say it is the only one).

All results [kernel], axioms ⊆ [propext, Quot.sound]; no hypotheses beyond the structures named.
-/

set_option autoImplicit false

namespace Nest
open Ctx

-- ## Head-step toolkit on marked terms (from R82's C92.lean)

def HF : Ctx → Prop
  | .hole => False
  | .S => True
  | .app f x => HF f ∧ HF x

def size : Ctx → Nat
  | .hole => 1
  | .S => 1
  | .app f x => size f + size x

theorem size_pos : ∀ C : Ctx, 0 < size C
  | .hole => by simp [size]
  | .S => by simp [size]
  | .app f x => by have := size_pos f; simp [size]; omega

theorem size_app_l (f x : Ctx) : size f < size (app f x) := by
  have := size_pos x; simp [size]; omega
theorem size_app_r (f x : Ctx) : size x < size (app f x) := by
  have := size_pos f; simp [size]; omega

theorem HSteps.snoc {C D E : Ctx} (h₁ : HSteps C D) (s : HStep D E) : HSteps C E :=
  h₁.trans (.tail s (.refl _))

def Stuck (C : Ctx) : Prop := ∀ D, ¬ HStep C D

theorem stuck_S : Stuck S := fun _ h => by cases h
theorem stuck_S1 (x : Ctx) : Stuck (app S x) := fun _ h => by
  cases h with
  | appL _ h => exact stuck_S _ h
theorem stuck_S2 (x y : Ctx) : Stuck (app (app S x) y) := fun _ h => by
  cases h with
  | appL _ h => exact stuck_S1 _ _ h

theorem no_into_S {C : Ctx} : ¬ HStep C S := fun h => by cases h
theorem no_into_S1 {C x : Ctx} : ¬ HStep C (app S x) := fun h => by
  cases h with
  | appL _ h => exact no_into_S h

theorem HStep.det {C D D' : Ctx} (h : HStep C D) (h' : HStep C D') : D = D' := by
  induction h generalizing D' with
  | S_red a b c =>
      cases h' with
      | S_red => rfl
      | appL _ h' => exact absurd h' (stuck_S2 _ _ _)
  | appL x h ih =>
      cases h' with
      | S_red => exact absurd h (stuck_S2 _ _ _)
      | appL _ h' => rw [ih h']

theorem HSteps.stuck_eq {C E : Ctx} (hs : Stuck C) (h : HSteps C E) : E = C := by
  cases h with
  | refl => rfl
  | tail s _ => exact absurd s (hs _)

/-- Determinism along paths: if `C` reaches the stuck `E`, every reduct of `C` reaches `E`. -/
theorem HSteps.det_path {C D E : Ctx} (hE : HSteps C E) (st : Stuck E) (hD : HSteps C D) : HSteps D E := by
  induction hD with
  | refl => exact hE
  | tail s _ ih =>
      cases hE with
      | refl => exact absurd s (st _)
      | tail s' r' =>
          rw [HStep.det s s'] at ih
          exact ih r'

theorem HStep.hf {C D : Ctx} (h : HStep C D) (hC : HF C) : HF D := by
  induction h with
  | S_red a b c =>
      simp [HF] at hC ⊢
      exact ⟨⟨hC.1.1, hC.2⟩, hC.1.2, hC.2⟩
  | appL x _ ih => exact ⟨ih hC.1, hC.2⟩

theorem HSteps.hf {C D : Ctx} (h : HSteps C D) (hC : HF C) : HF D := by
  induction h with
  | refl => exact hC
  | tail s _ ih => exact ih (s.hf hC)

theorem HStep.size_le {C D : Ctx} (h : HStep C D) : size C ≤ size D := by
  induction h with
  | S_red a b c => have := size_pos c; simp [size]; omega
  | appL x _ ih => simp [size]; omega

theorem HSteps.size_le {C D : Ctx} (h : HSteps C D) : size C ≤ size D := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans s.size_le ih

/-- The last step of a non-trivial path. -/
theorem HSteps.last {C E : Ctx} (h : HSteps C E) (hne : C ≠ E) : ∃ D, HSteps C D ∧ HStep D E := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail C D E s r ih =>
      by_cases hDE : D = E
      · subst hDE; exact ⟨C, .refl _, s⟩
      · obtain ⟨D', h1, h2⟩ := ih hDE
        exact ⟨D', .tail s h1, h2⟩

/-- `hnf_shape`: a head step producing `S p q` fired `S S b p`, and `q = b p`. -/
theorem hnf_shape {C p q : Ctx} (h : HStep C (app (app S p) q)) :
    ∃ b, C = app (app (app S S) b) p ∧ q = app b p := by
  cases h with
  | S_red a b c => exact ⟨b, rfl, rfl⟩
  | appL _ h => exact absurd h no_into_S1

-- ## Spines and counted paths

def mapps : Ctx → List Ctx → Ctx
  | f, [] => f
  | f, x :: xs => mapps (app f x) xs

theorem HStep.mapps {f f' : Ctx} (h : HStep f f') : ∀ xs, HStep (mapps f xs) (mapps f' xs)
  | [] => h
  | x :: xs => HStep.mapps (.appL x h) xs

theorem HSteps.mapps {f f' : Ctx} (h : HSteps f f') (xs : List Ctx) : HSteps (mapps f xs) (mapps f' xs) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (s.mapps xs) ih

theorem apps_snoc (f : Ctx) : ∀ (xs : List Ctx) (x : Ctx), mapps f (xs ++ [x]) = app (mapps f xs) x := by
  intro xs; induction xs generalizing f with
  | nil => intro x; rfl
  | cons y ys ih => intro x; exact ih (app f y) x

theorem spine_view : ∀ C : Ctx, ∃ h xs, C = mapps h xs ∧ (h = hole ∨ h = S)
  | .hole => ⟨hole, [], rfl, .inl rfl⟩
  | .S => ⟨S, [], rfl, .inr rfl⟩
  | .app f x => by
      obtain ⟨h, xs, e, hh⟩ := spine_view f
      exact ⟨h, xs ++ [x], by rw [apps_snoc, e], hh⟩

inductive HStepsN : Nat → Ctx → Ctx → Prop
  | refl (C : Ctx) : HStepsN 0 C C
  | tail {n : Nat} {C D E : Ctx} : HStep C D → HStepsN n D E → HStepsN (n + 1) C E

theorem HSteps.toN {C D : Ctx} (h : HSteps C D) : ∃ n, HStepsN n C D := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail s _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .tail s h⟩

theorem HStepsN.toSteps {n : Nat} {C D : Ctx} (h : HStepsN n C D) : HSteps C D := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail s ih

theorem HStepsN.det_path : ∀ {m n : Nat} {C D E : Ctx}, HStepsN n C E → Stuck E → HStepsN m C D →
    m ≤ n ∧ HStepsN (n - m) D E
  | 0, n, C, D, E, hE, _, hD => by cases hD; exact ⟨Nat.zero_le _, by simpa using hE⟩
  | m + 1, n, C, D, E, hE, st, hD => by
      cases hD with
      | tail s r =>
          cases hE with
          | refl => exact absurd s (st _)
          | @tail n' _ D' _ s' r' =>
              rw [HStep.det s' s] at r'
              obtain ⟨h1, h2⟩ := HStepsN.det_path r' st r
              exact ⟨by omega, by simpa [show n' + 1 - (m + 1) = n' - m by omega] using h2⟩

theorem HStepsN.mapps {n : Nat} {f f' : Ctx} (h : HStepsN n f f') (xs : List Ctx) :
    HStepsN n (mapps f xs) (mapps f' xs) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (s.mapps xs) ih

/-- Lemma M (nest monotonicity) for head steps. -/
theorem HStep.nestLe {C D : Ctx} (s : HStep C D) {n : Nat} (h : NestLe C n) : NestLe D n :=
  CStep.nestLe s.toCStep h

theorem nestLe_zero_apps : ∀ C : Ctx, NestLe C 0 → ∃ ys, C = mapps hole ys
  | .hole, _ => ⟨[], rfl⟩
  | .S, h => h.elim
  | .app f x, h => by
      obtain ⟨ys, e⟩ := nestLe_zero_apps f h
      exact ⟨ys ++ [x], by rw [apps_snoc, e]⟩


end Nest

namespace C92
open Ctx Nest

-- ## The coinductive hypothesis

/-- `T∞`-ness on marked terms: every member is hole-free and head-reduces to `S p q` with `p, q` members. -/
structure TinfClass (T : Ctx → Prop) : Prop where
  hf : ∀ t, T t → HF t
  unfold : ∀ t, T t → ∃ p q, HSteps t (app (app S p) q) ∧ T p ∧ T q

variable {T : Ctx → Prop}

theorem TinfClass.not_S (hT : TinfClass T) : ¬ T S := by
  intro h
  obtain ⟨p, q, hs, _, _⟩ := hT.unfold S h
  have := hs.stuck_eq stuck_S
  cases this

/-- **(Div)** a member applied to a non-empty argument list never reaches an arity-2 S-hnf. -/
theorem TinfClass.div (hT : TinfClass T) : ∀ (n : Nat) (L : Ctx) (xs : List Ctx), T L → xs ≠ [] →
    ∀ a b, ¬ HStepsN n (mapps L xs) (app (app S a) b) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro L xs hL hxs a b h
    obtain ⟨p, q, hs, hp, _⟩ := hT.unfold L hL
    obtain ⟨k, hk⟩ := hs.toN
    cases xs with
    | nil => exact hxs rfl
    | cons v rest =>
      have h1 : HStepsN (k + 1) (mapps L (v :: rest)) (mapps p (v :: app q v :: rest)) := by
        have h2 := hk.mapps (v :: rest)
        have h3 : HStep (mapps (app (app S p) q) (v :: rest)) (mapps p (v :: app q v :: rest)) :=
          (HStep.S_red p q v).mapps rest
        -- append one step
        have snocN : ∀ {m : Nat} {A B C' : Ctx}, HStepsN m A B → HStep B C' → HStepsN (m + 1) A C' := by
          intro m A B C' hAB s
          induction hAB with
          | refl => exact .tail s (.refl _)
          | tail s' _ ih' => exact .tail s' (ih' s)
        exact snocN h2 h3
      obtain ⟨hle, hrest⟩ := HStepsN.det_path h (stuck_S2 a b) h1
      exact ih (n - (k + 1)) (by omega) p (v :: app q v :: rest) hp (by simp) a b hrest

-- ## Substitution of the hole

def sub : Ctx → Ctx → Ctx
  | .hole, L => L
  | .S, _ => S
  | .app f x, L => app (sub f L) (sub x L)

theorem sub_hf : ∀ {C : Ctx} (L : Ctx), HF C → sub C L = C
  | .hole, _, h => h.elim
  | .S, _, _ => rfl
  | .app f x, L, h => by simp [sub, sub_hf L h.1, sub_hf L h.2]

theorem sub_apps (L : Ctx) : ∀ (f : Ctx) (xs : List Ctx), sub (mapps f xs) L = mapps (sub f L) (xs.map (sub · L))
  | f, [] => rfl
  | f, x :: xs => by simp [mapps, sub_apps L (app f x) xs, sub]

-- ## Lemma L (the last-argument lemma), in mirrored form

/-- If `sub C L` head-reduces to `S p q` (members `p`, `q`), `C` has the hole at nest `≤ 1` and is not a bare
hole, then the mirrored path of `C` reaches `S p' q'` with `p' = hole` (and `p = L`) or `q' = hole` (and `q = L`). -/
theorem TinfClass.mirror (hT : TinfClass T) {L : Ctx} (hL : T L) {p q : Ctx} (hp : T p) (hq : T q) :
    ∀ {A E : Ctx}, HSteps A E → E = app (app S p) q → ∀ C, sub C L = A → NestLe C 1 → 2 ≤ size C →
    ∃ C', HSteps C C' ∧ ((∃ q', C' = app (app S hole) q' ∧ sub q' L = q ∧ p = L) ∨
                         (∃ p', C' = app (app S p') hole ∧ sub p' L = p ∧ q = L)) := by
  intro A E hAE
  induction hAE with
  | @refl A =>
      intro hE C hC hn hs
      subst hE
      obtain ⟨h, xs, rfl, hh⟩ := spine_view C
      rcases hh with rfl | rfl
      · cases xs with
        | nil => simp [mapps, size] at hs
        | cons v rest =>
            exfalso
            have hC' : mapps L ((v :: rest).map (sub · L)) = app (app S p) q := by
              rw [sub_apps] at hC; simpa [sub] using hC
            have h0 : HStepsN 0 (mapps L ((v :: rest).map (sub · L))) (app (app S p) q) := by
              rw [hC']; exact HStepsN.refl _
            exact hT.div 0 L ((v :: rest).map (sub · L)) hL (by simp) p q h0
      · -- `C = mapps S xs` equals `S p q` after substitution: exactly two arguments
        match xs, hC with
        | [], hC => simp [mapps, sub] at hC
        | [a], hC => simp [mapps, sub] at hC
        | [a, b], hC =>
            simp [mapps, sub] at hC
            obtain ⟨rfl, rfl⟩ := hC
            have hn' : NestLe a 0 ∨ NestLe b 0 := by
              rcases hn with (h | h) | h
              · exact h.elim
              · exact Or.inl h
              · exact Or.inr h
            rcases hn' with h | h
            · obtain ⟨ys, rfl⟩ := nestLe_zero_apps a h
              cases ys with
              | nil => exact ⟨_, .refl _, .inl ⟨b, rfl, rfl, rfl⟩⟩
              | cons y ys =>
                  exfalso
                  obtain ⟨p₁, q₁, hs₁, _, _⟩ := hT.unfold _ hp
                  obtain ⟨k, hk⟩ := hs₁.toN
                  rw [sub_apps] at hk; simp only [sub] at hk
                  exact hT.div k L _ hL (by simp) p₁ q₁ hk
            · obtain ⟨ys, rfl⟩ := nestLe_zero_apps b h
              cases ys with
              | nil => exact ⟨_, .refl _, .inr ⟨a, rfl, rfl, rfl⟩⟩
              | cons y ys =>
                  exfalso
                  obtain ⟨p₁, q₁, hs₁, _, _⟩ := hT.unfold _ hq
                  obtain ⟨k, hk⟩ := hs₁.toN
                  rw [sub_apps] at hk; simp only [sub] at hk
                  exact hT.div k L _ hL (by simp) p₁ q₁ hk
        | a :: b :: c :: rest, hC =>
            exfalso
            have : HStep (sub (mapps S (a :: b :: c :: rest)) L)
                (mapps (app (app (sub a L) (sub c L)) (app (sub b L) (sub c L))) (rest.map (sub · L))) := by
              rw [sub_apps]; exact (HStep.S_red (sub a L) (sub b L) (sub c L)).mapps _
            rw [hC] at this
            exact stuck_S2 _ _ _ this
  | @tail A D E s r ih =>
      intro hE C hC hn hs
      obtain ⟨h, xs, rfl, hh⟩ := spine_view C
      rcases hh with rfl | rfl
      · cases xs with
        | nil => simp [mapps, size] at hs
        | cons v rest =>
            exfalso
            subst hE
            obtain ⟨k, hk⟩ := (HSteps.tail s r).toN
            rw [← hC, sub_apps] at hk; simp only [sub] at hk
            exact hT.div k L _ hL (by simp) p q hk
      · match xs, hC with
        | [], hC => simp [mapps, sub] at hC; subst hC; exact absurd s (stuck_S _)
        | [a], hC => simp [mapps, sub] at hC; subst hC; exact absurd s (stuck_S1 _ _)
        | [a, b], hC => simp [mapps, sub] at hC; subst hC; exact absurd s (stuck_S2 _ _ _)
        | a :: b :: c :: rest, hC =>
            have st : HStep (mapps S (a :: b :: c :: rest)) (mapps (app (app a c) (app b c)) rest) :=
              (HStep.S_red a b c).mapps rest
            have st' : HStep A (sub (mapps (app (app a c) (app b c)) rest) L) := by
              rw [← hC, sub_apps, sub_apps]; exact (HStep.S_red (sub a L) (sub b L) (sub c L)).mapps _
            have hD : D = sub (mapps (app (app a c) (app b c)) rest) L := HStep.det s st'
            obtain ⟨C', h1, h2⟩ := ih hE _ hD.symm (st.nestLe hn) (Nat.le_trans hs st.size_le)
            exact ⟨C', .tail st h1, h2⟩

/-- **Lemma L.** If a member `L` is the last argument of a term `app X L` (X hole-free) that head-reduces to
`S p q` with members `p`, `q`, then `p = L` or `q = L`. -/
theorem TinfClass.lemmaL (hT : TinfClass T) {X L p q : Ctx} (hX : HF X) (hL : T L) (hp : T p) (hq : T q)
    (h : HSteps (app X L) (app (app S p) q)) : p = L ∨ q = L := by
  obtain ⟨C', _, h2 | h2⟩ := hT.mirror hL hp hq h rfl (app X hole)
    (by simp [sub, sub_hf L hX]) (Or.inr trivial) (by have := size_pos X; simp [size]; omega)
  · obtain ⟨_, _, _, e⟩ := h2; exact .inl e
  · obtain ⟨_, _, _, e⟩ := h2; exact .inr e

-- ## The comb lemma

/-- A term whose last argument is an application stays so under head steps. -/
def LC (C : Ctx) : Prop := ∃ D e f, C = app D (app e f)

theorem LC.step {C D : Ctx} (h : LC C) (s : HStep C D) : LC D := by
  obtain ⟨D₀, e, f, rfl⟩ := h
  cases s with
  | S_red a b c => exact ⟨_, _, _, rfl⟩
  | appL _ _ => exact ⟨_, _, _, rfl⟩

theorem LC.steps {C D : Ctx} (h : LC C) (s : HSteps C D) : LC D := by
  induction s with
  | refl => exact h
  | tail s _ ih => exact ih (h.step s)

theorem comb0 : ∀ {C E : Ctx}, HSteps C E → ∀ w p', C = app w hole → E = app (app S p') hole → w = app S p' := by
  intro C E h
  induction h with
  | refl => intro w p' h1 h2; rw [h1] at h2; injection h2
  | @tail C D E s r ih =>
      intro w p' h1 h2
      subst h1
      cases s with
      | S_red a b c =>
          exfalso
          have := (show LC (app (app a hole) (app b hole)) from ⟨_, _, _, rfl⟩).steps r
          rw [h2] at this
          obtain ⟨_, _, _, e⟩ := this
          injection e with _ e2; cases e2
      | appL _ s' =>
          have := ih _ p' rfl h2
          subst this
          exact absurd s' no_into_S1

theorem lc_target {q' : Ctx} : ∀ {D E : Ctx}, HSteps D E → LC D → E = app (app S hole) q' → D = E := by
  intro D E h
  induction h with
  | refl => intro _ _; rfl
  | @tail D D₁ E s r ih =>
      intro hD hE
      have e := ih (hD.step s) hE
      subst e
      exfalso
      subst hE
      obtain ⟨b, rfl, _⟩ := hnf_shape s
      obtain ⟨_, _, _, e⟩ := hD
      injection e with _ e2; cases e2

theorem comb1 : ∀ {C E : Ctx}, HSteps C E → ∀ w q', C = app w hole → E = app (app S hole) q' → HF w →
    ∃ b, HSteps w (app (app S S) b) ∧ q' = app b hole := by
  intro C E h
  induction h with
  | refl => intro w q' h1 h2 hw; rw [h1] at h2; injection h2 with e1 e2; subst e1; exact (hw.2).elim
  | @tail C D E s r ih =>
      intro w q' h1 h2 hw
      subst h1
      cases s with
      | S_red a b c =>
          have e := lc_target r ⟨_, _, _, rfl⟩ h2
          rw [h2] at e
          injection e with e1 e2
          injection e1 with e3
          subst e3
          exact ⟨b, .refl _, e2.symm⟩
      | appL _ s' =>
          obtain ⟨b, h3, h4⟩ := ih _ q' rfl h2 (s'.hf hw)
          exact ⟨b, .tail s' h3, h4⟩

def tailS (f : Ctx) : Nat → Ctx
  | 0 => f
  | j + 1 => app (tailS f j) S

theorem tailS_app (u : Ctx) : ∀ j, tailS (app u S) j = tailS u (j + 1)
  | 0 => rfl
  | j + 1 => by simp [tailS, tailS_app u j]

theorem size_tailS (f : Ctx) : ∀ j, size (tailS f j) = size f + j
  | 0 => rfl
  | j + 1 => by simp [tailS, size, size_tailS f j]; omega

theorem inv_tail : ∀ (m : Nat) {w u E : Ctx}, HStep w E → E = tailS (app (app S S) u) m →
    ∃ u', w = tailS (app (app S S) u') (m + 1) ∧ u = app u' S
  | 0, w, u, E, h, hE => by
      cases h with
      | S_red a b c =>
          simp only [tailS] at hE
          injection hE with e1 e2
          injection e1 with e3 e4
          subst e3; subst e4
          exact ⟨b, rfl, e2.symm⟩
      | appL _ h =>
          simp only [tailS] at hE
          injection hE with e1 e2
          subst e1
          exact absurd h no_into_S1
  | m + 1, w, u, E, h, hE => by
      cases h with
      | S_red a b c =>
          simp only [tailS] at hE
          injection hE with e1 e2
          cases e2
      | appL _ h =>
          simp only [tailS] at hE
          injection hE with e1 e2
          subst e2
          obtain ⟨u', rfl, rfl⟩ := inv_tail m h e1
          exact ⟨u', rfl, rfl⟩

theorem lit_shape : ∀ {w E : Ctx}, HSteps w E → ∀ m v, E = tailS (app (app S S) v) m →
    ∃ u j, w = tailS (app (app S S) u) (m + j) ∧ v = tailS u j := by
  intro w E h
  induction h with
  | refl => intro m v hE; exact ⟨v, 0, by simpa using hE, rfl⟩
  | @tail w D E s r ih =>
      intro m v hE
      obtain ⟨u, j, hD, hv⟩ := ih m v hE
      obtain ⟨u', rfl, rfl⟩ := inv_tail (m + j) s hD
      exact ⟨u', j + 1, by simp [Nat.add_assoc], by rw [hv, tailS_app]⟩

def Bk : Nat → Ctx → Ctx
  | 0, x => x
  | k + 1, x => app (app S S) (Bk k x)

theorem Bk_ne_S : ∀ (k : Nat) (P : Ctx), Bk k (app S P) ≠ S
  | 0, _, h => by cases h
  | _ + 1, _, h => by cases h

/-- **Comb lemma.** If `p` and `w p` are members (w hole-free), then `w = B^k (S P)` literally with `P` a member. -/
theorem TinfClass.comb (hT : TinfClass T) : ∀ (n : Nat) {w p : Ctx}, size w ≤ n → HF w → T p → T (app w p) →
    ∃ k P, w = Bk k (app S P) ∧ T P := by
  intro n
  induction n with
  | zero => intro w p h; exact absurd h (by have := size_pos w; omega)
  | succ n ih =>
    intro w p hsz hw hp hwp
    obtain ⟨p₁, q₁, hs, hp₁, hq₁⟩ := hT.unfold _ hwp
    obtain ⟨C', hC', h2 | h2⟩ := hT.mirror hp hp₁ hq₁ hs rfl (app w hole)
      (by simp [sub, sub_hf p hw]) (Or.inr trivial) (by have := size_pos w; simp [size]; omega)
    · obtain ⟨q', rfl, hq', hpp⟩ := h2
      obtain ⟨b, hb, rfl⟩ := comb1 hC' w q' rfl rfl hw
      have hbf : HF b := (hb.hf hw).2
      have hq₁' : q₁ = app b p := by rw [← hq']; simp [sub, sub_hf p hbf]
      obtain ⟨u, j, hwu, hbu⟩ := lit_shape hb 0 b (by rfl)
      simp at hwu
      have hsb : size b ≤ n := by
        have h1 := size_tailS (app (app S S) u) j
        have h2 := size_tailS u j
        rw [← hwu] at h1; rw [← hbu] at h2
        simp [size] at h1; omega
      obtain ⟨k, P, hbk, hP⟩ := ih hsb hbf hp (hq₁' ▸ hq₁)
      cases j with
      | zero =>
          simp [tailS] at hwu hbu
          exact ⟨k + 1, P, by rw [hwu, ← hbu, hbk]; rfl, hP⟩
      | succ j =>
          exfalso
          rw [hbk] at hbu
          cases k with
          | zero =>
              simp [Bk, tailS] at hbu
              exact hT.not_S (hbu.2 ▸ hP)
          | succ k =>
              simp [Bk, tailS] at hbu
              exact Bk_ne_S k P hbu.2
    · obtain ⟨p', rfl, hp', _⟩ := h2
      have hw' := comb0 hC' w p' rfl rfl
      subst hw'
      have : sub p' p = p' := sub_hf p hw.2
      exact ⟨0, p', rfl, this ▸ hp' ▸ hp₁⟩

-- ## Right spines and the last-argument chain

inductive RSp : Ctx → Ctx → Prop
  | refl (L : Ctx) : RSp L L
  | step {f x A : Ctx} : RSp x A → RSp (app f x) A

theorem RSp.size_le {L A : Ctx} (h : RSp L A) : size A ≤ size L := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (size_app_r _ _))

theorem RSp.trans {L A B : Ctx} (h₁ : RSp L A) (h₂ : RSp A B) : RSp L B := by
  induction h₁ with
  | refl => exact h₂
  | step _ ih => exact .step (ih h₂)

theorem RSp.antisymm {L A : Ctx} (h₁ : RSp L A) (h₂ : RSp A L) : A = L := by
  cases h₁ with
  | refl => rfl
  | @step f x _ h =>
      have := h.size_le; have := h₂.size_le; have := size_app_r f x; omega

theorem RSp.total {L A A' : Ctx} (h : RSp L A) (h' : RSp L A') : RSp A A' ∨ RSp A' A := by
  induction h with
  | refl => exact .inl h'
  | @step f x A h ih =>
      cases h' with
      | refl => exact .inr (.step h)
      | step h' => exact ih h'

theorem last_rsp : ∀ {C E : Ctx}, HSteps C E → ∀ X L Y M, C = app X L → E = app Y M → RSp M L := by
  intro C E h
  induction h with
  | refl => intro X L Y M h1 h2; rw [h1] at h2; injection h2 with _ e; subst e; exact .refl _
  | @tail C D E s r ih =>
      intro X L Y M h1 h2
      subst h1
      cases s with
      | S_red a b c => exact (ih _ _ Y M rfl h2).trans (.step (.refl _))
      | appL _ _ => exact ih _ _ Y M rfl h2

theorem lastArg_chain : ∀ {C E : Ctx}, HSteps C E → ∀ X L Y M, C = app X L → E = app Y M →
    ∀ A, RSp M A → RSp A L → ∃ X', HSteps C (app X' A) ∧ HSteps (app X' A) E := by
  intro C E h
  induction h with
  | refl =>
      intro X L Y M h1 h2 A hMA hAL
      rw [h1] at h2; injection h2 with _ e; subst e
      have := hAL.antisymm hMA; subst this
      exact ⟨X, by rw [h1]; exact .refl _, by rw [h1]; exact .refl _⟩
  | @tail C D E s r ih =>
      intro X L Y M h1 h2 A hMA hAL
      by_cases hA : A = L
      · subst hA; subst h1; exact ⟨X, .refl _, .tail s r⟩
      · subst h1
        cases s with
        | S_red a b c =>
            have hMb := last_rsp r _ _ Y M rfl h2
            rcases hMA.total hMb with h | h
            · obtain ⟨X', h3, h4⟩ := ih _ _ Y M rfl h2 A hMA h
              exact ⟨X', HSteps.tail (HStep.S_red a b L) h3, h4⟩
            · cases h with
              | refl => obtain ⟨X', h3, h4⟩ := ih _ _ Y M rfl h2 _ hMA (.refl _)
                        exact ⟨X', HSteps.tail (HStep.S_red a b L) h3, h4⟩
              | step h => exact absurd (h.antisymm hAL) hA
        | appL _ s' =>
            obtain ⟨X', h3, h4⟩ := ih _ _ Y M rfl h2 A hMA hAL
            exact ⟨X', HSteps.tail (HStep.appL _ s') h3, h4⟩

theorem size_Bk_lt : ∀ (k : Nat) (P : Ctx), size P < size (Bk k (app S P))
  | 0, _ => size_app_r _ _
  | k + 1, P => Nat.lt_trans (size_Bk_lt k P) (size_app_r _ _)

theorem rsp_Bk : ∀ (k : Nat) (P : Ctx), RSp (Bk k (app S P)) P
  | 0, _ => .step (.refl _)
  | k + 1, P => .step (rsp_Bk k P)

theorem Bk_spine : ∀ (k : Nat) (P L₀ : Ctx), RSp (Bk k (app S P)) L₀ → RSp P L₀ ∨ size P < size L₀
  | 0, P, L₀, h => by
      cases h with
      | refl => exact .inr (size_app_r _ _)
      | step h => exact .inl h
  | k + 1, P, L₀, h => by
      cases h with
      | refl => exact .inr (size_Bk_lt (k + 1) P)
      | step h => exact Bk_spine k P L₀ h

theorem inv_SSwp {D₀ w p : Ctx} (h : HStep D₀ (app (app (app S S) w) p)) :
    (∃ b, D₀ = app (app (app S (app S S)) b) w ∧ p = app b w) ∨
    (∃ u, D₀ = app (app (app (app S S) u) S) p ∧ w = app u S) := by
  cases h with
  | S_red a b c => exact .inl ⟨b, rfl, rfl⟩
  | appL _ h =>
      obtain ⟨u', rfl, rfl⟩ := inv_tail 0 h rfl
      exact .inr ⟨u', rfl, rfl⟩

-- ## The descent

/-- **C92.** No predicate `T` closed under unfolding into arity-2 S-hnfs is inhabited: no closed S-term has
infinitary normal form T∞. -/
theorem no_Tinf (hT : TinfClass T) : ∀ t, ¬ T t := by
  suffices h : ∀ n t, size t ≤ n → ¬ T t from fun t => h _ t (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro t h; exact absurd h (by have := size_pos t; omega)
  | succ n ih =>
    intro N hsz hN
    have hNf := hT.hf N hN
    obtain ⟨p, q, hs, hp, hq⟩ := hT.unfold N hN
    by_cases hlit : N = app (app S p) q
    · subst hlit
      exact ih p (by have := size_app_l (app S p) q; have := size_app_r S p; omega) hp
    · obtain ⟨D, hND, hD⟩ := hs.last hlit
      obtain ⟨w, rfl, rfl⟩ := hnf_shape hD
      have hDf := hND.hf hNf
      have hw : HF w := hDf.1.2
      obtain ⟨k, P, rfl, hP⟩ := hT.comb _ (Nat.le_refl _) hw hp hq
      -- where does `S S w p` come from?
      by_cases hlit2 : N = app (app (app S S) (Bk k (app S P))) p
      · subst hlit2
        exact ih P (by
          have h1 := size_Bk_lt k P
          have h2 := size_app_r (app S S) (Bk k (app S P))
          have h3 := size_app_l (app (app S S) (Bk k (app S P))) p
          omega) hP
      · obtain ⟨D₀, hN0, hD0⟩ := hND.last hlit2
        rcases inv_SSwp hD0 with ⟨b, rfl, rfl⟩ | ⟨u, rfl, hu⟩
        · -- `D₀ = S (S S) b w`, `p = b w`
            obtain ⟨X₀, L₀, rfl⟩ : ∃ X L, N = app X L := by
              cases hs with
              | refl => exact absurd rfl hlit
              | tail s _ => cases s <;> exact ⟨_, _, rfl⟩
            have hw0 := last_rsp hN0 X₀ L₀ _ _ rfl rfl
            rcases Bk_spine k P L₀ hw0 with h | h
            · obtain ⟨X', h3, h4⟩ := lastArg_chain hN0 X₀ L₀ _ _ rfl rfl P (rsp_Bk k P) h
              have hX' : HF X' := (h3.hf hNf).1
              have hpath := hs.det_path (stuck_S2 _ _) h3
              rcases hT.lemmaL hX' hP hp hq hpath with e | e
              · have := size_Bk_lt k P
                have := size_app_r b (Bk k (app S P))
                rw [e] at this; omega
              · have := size_Bk_lt k P
                have := size_app_l (Bk k (app S P)) (app b (Bk k (app S P)))
                rw [e] at this; omega
            · exact ih P (by have := size_app_r X₀ L₀; omega) hP
        · -- `D₀ = S S u S p` with `w = u S`: impossible for a comb
            exfalso
            cases k with
            | zero =>
                simp only [Bk] at hu
                injection hu with e1 e2; subst e2; exact hT.not_S hP
            | succ k =>
                simp only [Bk] at hu
                injection hu with e1 e2; exact Bk_ne_S k P e2

/-- **Consistency witness** for `TinfClass`: the empty predicate (by `no_Tinf`, the only one). -/
theorem TinfClass.witness : TinfClass (fun _ => False) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

-- ## Kernel terms

/-- Read a kernel term as a marked term: `S ↦ S`, `K ↦ □` (a K-free term is hole-free). -/
def ofTerm : Term → Ctx
  | .S => .S
  | .K => .hole
  | .app t u => .app (ofTerm t) (ofTerm u)

theorem hf_ofTerm {t : Term} (h : KFree t) : HF (ofTerm t) := by
  induction h with
  | S => trivial
  | app _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- A kernel head step is a marked head step. -/
theorem HeadStep.ofTerm {t u : Term} (h : HeadStep t u) : HStep (C92.ofTerm t) (C92.ofTerm u) := by
  induction h with
  | root f g x => exact HStep.S_red _ _ _
  | arg a _ ih => exact HStep.appL _ ih

theorem HeadSteps.ofTerm {t u : Term} (h : HeadSteps t u) : HSteps (C92.ofTerm t) (C92.ofTerm u) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (HeadStep.ofTerm s) ih

/-- `T∞`-ness over kernel terms with head reduction: every member is K-free and head-reduces (`HeadSteps`) to
`S p q` with `p, q` members. -/
structure HeadTinf (T : Term → Prop) : Prop where
  kfree : ∀ t, T t → KFree t
  unfold : ∀ t, T t → ∃ p q, HeadSteps t (Term.app (Term.app Term.S p) q) ∧ T p ∧ T q

/-- **Consistency witness** for `HeadTinf`: the empty predicate (by `no_Tinf_head`, the only one). -/
theorem HeadTinf.witness : HeadTinf (fun _ => False) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-- A `HeadTinf` class read as marked terms is a `TinfClass`. -/
theorem HeadTinf.toClass {T : Term → Prop} (hT : HeadTinf T) :
    TinfClass (fun C => ∃ t, T t ∧ ofTerm t = C) where
  hf := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf_ofTerm (hT.kfree t ht)
  unfold := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, q, hs, hp, hq⟩ := hT.unfold t ht
    exact ⟨ofTerm p, ofTerm q, HeadSteps.ofTerm hs, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩

/-- **C92 over kernel terms, head reduction** [kernel]: no K-free term has INF T∞. -/
theorem no_Tinf_head {T : Term → Prop} (hT : HeadTinf T) : ∀ t, ¬ T t :=
  fun t ht => no_Tinf hT.toClass (ofTerm t) ⟨t, ht, rfl⟩

/-- `T∞`-ness over kernel terms with arbitrary reduction: every member is K-free and reduces (`⟶*`) to `S p q` with
`p, q` members. -/
structure ConvTinf (T : Term → Prop) : Prop where
  kfree : ∀ t, T t → KFree t
  unfold : ∀ t, T t → ∃ p q, (t ⟶* Term.app (Term.app Term.S p) q) ∧ T p ∧ T q

/-- **Consistency witness** for `ConvTinf`: the empty predicate (by `no_Tinf_conv`, the only one). -/
theorem ConvTinf.witness : ConvTinf (fun _ => False) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-- A K-free head reduct of spine length `≤ 2` convertible with `S a b` is `S x y` with `x ≅ a`, `y ≅ b`. -/
theorem hnf2_of_spine_le_two {w a b : Term} (hK : KFree w) (hw : spineLength w ≤ 2)
    (h : Joinable w (Term.app (Term.app Term.S a) b)) :
    ∃ x y, w = Term.app (Term.app Term.S x) y ∧ Joinable x a ∧ Joinable y b := by
  obtain ⟨z, hwz, hz⟩ := h
  obtain ⟨a', b', rfl, ha, hb⟩ := Steps.hnf2_shape hz
  match w, hK, hwz, hw with
  | .S, _, h, _ => cases Steps.S_shape h
  | .app .S _, _, h, _ =>
    obtain ⟨_, e, _⟩ := Steps.app_S_shape h
    injection e with e1; cases e1
  | .app (.app .S x) y, _, h, _ =>
    obtain ⟨x', y', e, hx, hy⟩ := Steps.hnf2_shape h
    injection e with e1 e2; injection e1 with _ e3
    exact ⟨x, y, rfl, ⟨x', hx, by rw [← e3]; exact ha⟩, ⟨y', hy, by rw [← e2]; exact hb⟩⟩
  | .app (.app (.app _ _) _) _, _, _, hw => simp [_root_.spineLength] at hw
  | .app .K _, .app hk _, _, _ => cases hk
  | .app (.app .K _) _, .app (.app hk _) _, _, _ => cases hk

/-- The convertibility saturation of a `ConvTinf` class is a `HeadTinf` class (head normalisation). -/
theorem ConvTinf.toHead {T : Term → Prop} (hT : ConvTinf T) :
    HeadTinf (fun t => KFree t ∧ ∃ u, T u ∧ Joinable t u) where
  kfree := fun _ h => h.1
  unfold := by
    rintro t ⟨hK, u, hu, htu⟩
    obtain ⟨p, q, hs, hp, hq⟩ := hT.unfold u hu
    obtain ⟨a, b, ht, hpa, hqb⟩ := hnf2_of_joinable htu.symm hs
    obtain ⟨w, hw, hsp⟩ := headSteps_of_hnf hK ht (by simp [_root_.spineLength])
    have hKw : KFree w := hK.of_steps hw.steps
    obtain ⟨z, h1, h2⟩ := confluence hw.steps ht
    obtain ⟨x, y, rfl, hx, hy⟩ := hnf2_of_spine_le_two hKw hsp ⟨z, h1, h2⟩
    cases hKw with
    | app hl hy' =>
      cases hl with
      | app _ hx' =>
        exact ⟨x, y, hw, ⟨hx', p, hp, hx.trans hpa.symm⟩, ⟨hy', q, hq, hy.trans hqb.symm⟩⟩

/-- **C92 over kernel terms, any reduction** [kernel]: no predicate on K-free terms closed under reduction to
`S p q` with members `p, q` is inhabited. -/
theorem no_Tinf_conv {T : Term → Prop} (hT : ConvTinf T) : ∀ t, ¬ T t := fun t ht =>
  no_Tinf_head hT.toHead t ⟨hT.kfree t ht, t, ht, ⟨t, Steps.refl _, Steps.refl _⟩⟩

-- ## Controls (reviewer's additions, R82 review)

/-- Depth-indexed approximants of "INF(t) = T∞" (inductive in n, no coinduction). -/
def TD : Nat → Ctx → Prop
  | 0, t => HF t
  | n + 1, t => HF t ∧ ∃ p q, HSteps t (app (app S p) q) ∧ TD n p ∧ TD n q

theorem hnf_unique {t p q p' q' : Ctx} (h : HSteps t (app (app S p) q)) (h' : HSteps t (app (app S p') q')) :
    p = p' ∧ q = q' := by
  have h2 := HSteps.det_path h (stuck_S2 p q) h'
  have e := h2.stuck_eq (stuck_S2 p' q')
  injection e with e1 e2; injection e1 with _ e3
  exact ⟨e3, e2⟩

/-- The ∀-depth (greatest fixed point) set is a `TinfClass`: the report's hypothesis is the gfp, not a lfp. -/
theorem gfp_is_class : TinfClass (fun t => ∀ n, TD n t) where
  hf := fun t h => h 0
  unfold := by
    intro t h
    obtain ⟨_, p, q, hs, _, _⟩ := h 1
    refine ⟨p, q, hs, fun n => ?_, fun n => ?_⟩
    · obtain ⟨_, p', q', hs', hp', _⟩ := h (n + 1)
      obtain ⟨rfl, rfl⟩ := hnf_unique hs hs'; exact hp'
    · obtain ⟨_, p', q', hs', _, hq'⟩ := h (n + 1)
      obtain ⟨rfl, rfl⟩ := hnf_unique hs hs'; exact hq'

/-- C92 restated: every closed term has a finite complete-T∞ depth. -/
theorem finite_depth (t : Ctx) : ¬ ∀ n, TD n t := no_Tinf gfp_is_class t

/-- Depth-indexed complete-T∞ approximants over kernel terms (head reduction). -/
def KTD : Nat → Term → Prop
  | 0, t => KFree t
  | n + 1, t => KFree t ∧ ∃ p q, HeadSteps t (Term.app (Term.app Term.S p) q) ∧ KTD n p ∧ KTD n q

theorem KTD.toTD : ∀ (n : Nat) (t : Term), KTD n t → TD n (ofTerm t)
  | 0, _, h => hf_ofTerm h
  | n + 1, _, ⟨hK, p, q, hs, hp, hq⟩ =>
      ⟨hf_ofTerm hK, ofTerm p, ofTerm q, HeadSteps.ofTerm hs, KTD.toTD n p hp, KTD.toTD n q hq⟩

/-- **C92 restated over kernel terms** [kernel]: every K-free term has a finite complete-T∞ depth. -/
theorem finite_depth_term (t : Term) : ¬ ∀ n, KTD n t :=
  fun h => finite_depth (ofTerm t) (fun n => KTD.toTD n t (h n))


-- A sound evaluator, to show the approximants are inhabited (non-vacuity control).
def hfb : Ctx → Bool
  | .hole => false
  | .S => true
  | .app f x => hfb f && hfb x

theorem hfb_sound : ∀ C, hfb C = true → HF C
  | .hole, h => by simp [hfb] at h
  | .S, _ => trivial
  | .app f x, h => by
      simp [hfb] at h
      exact ⟨hfb_sound f h.1, hfb_sound x h.2⟩

def hstep : Ctx → Option Ctx
  | .app (.app (.app .S a) b) c => some (app (app a c) (app b c))
  | .app f x => (hstep f).map (fun f' => app f' x)
  | _ => none

theorem hstep_sound : ∀ C D, hstep C = some D → HStep C D := by
  intro C
  induction C with
  | hole => intro D h; simp [hstep] at h
  | S => intro D h; simp [hstep] at h
  | app f x ihf _ =>
      intro D h
      match f, ihf, h with
      | .app (.app .S a) b, _, h =>
          simp [hstep] at h; subst h; exact HStep.S_red a b x
      | .hole, _, h => simp [hstep] at h
      | .S, _, h => simp [hstep] at h
      | .app .hole y, ihf, h => simp [hstep] at h
      | .app .S y, ihf, h => simp [hstep] at h
      | .app (.app .hole z) y, ihf, h => simp [hstep] at h
      | .app (.app (.app g z) w) y, ihf, h =>
          simp only [hstep] at h
          cases e : hstep (app (app (app g z) w) y) with
          | none => rw [e] at h; simp at h
          | some f' =>
              rw [e] at h; simp at h; subst h
              exact HStep.appL x (ihf f' e)

def hnfFuel : Nat → Ctx → Option (Ctx × Ctx)
  | 0, _ => none
  | fuel + 1, C =>
      match C with
      | .app (.app .S p) q => some (p, q)
      | _ => match hstep C with
             | some D => hnfFuel fuel D
             | none => none

theorem hnfFuel_sound : ∀ n C p q, hnfFuel n C = some (p, q) → HSteps C (app (app S p) q) := by
  intro n
  induction n with
  | zero => intro C p q h; simp [hnfFuel] at h
  | succ n ih =>
      intro C p q h
      unfold hnfFuel at h
      split at h
      · injection h with h; injection h with e1 e2; subst e1; subst e2; exact .refl _
      · revert h
        cases e : hstep C with
        | none => intro h; cases h
        | some D => intro h; exact .tail (hstep_sound C D e) (ih D p q h)

def tdc (fuel : Nat) : Nat → Ctx → Bool
  | 0, t => hfb t
  | n + 1, t => hfb t && (match hnfFuel fuel t with
      | some (p, q) => tdc fuel n p && tdc fuel n q
      | none => false)

theorem tdc_sound (fuel : Nat) : ∀ n t, tdc fuel n t = true → TD n t := by
  intro n
  induction n with
  | zero => intro t h; exact hfb_sound t h
  | succ n ih =>
      intro t h
      simp only [tdc, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨hfb_sound t h1, ?_⟩
      cases e : hnfFuel fuel t with
      | none => rw [e] at h2; simp at h2
      | some pq =>
          obtain ⟨p, q⟩ := pq
          rw [e] at h2; simp only [Bool.and_eq_true] at h2
          exact ⟨p, q, hnfFuel_sound fuel t p q e, ih p h2.1, ih q h2.2⟩

/-- R81's 16-leaf champion c (B³ x) S. -/
def champ : Ctx := (app (app (app (app S (app S S)) (app S S)) (app (app S S) (app (app S S) (app (app S S) (app S (app S (app S S))))))) S)

/-- Non-vacuity control: the approximants are inhabited by a closed term up to depth 5. -/
theorem champ_TD5 : TD 5 champ := tdc_sound 200 5 champ (by decide)

/-- ... and depth 6 fails for it (so the gfp test genuinely bites at depth 6 for this term, consistent with R81). -/
theorem champ_not_tdc6 : tdc 3000 6 champ = false := by decide

-- Kernel-term control (Stage 554 review m1): the approximants `KTD` over `Term` are inhabited too.

/-- Boolean K-freeness. -/
def kfb : Term → Bool
  | .S => true
  | .K => false
  | .app f x => kfb f && kfb x

theorem kfb_sound : ∀ t, kfb t = true → KFree t
  | .S, _ => .S
  | .K, h => by simp [kfb] at h
  | .app f x, h => by
      simp [kfb] at h
      exact .app (kfb_sound f h.1) (kfb_sound x h.2)

/-- one head step on kernel terms, as a function. -/
def hstepT : Term → Option Term
  | .app (.app (.app .S a) b) c => some (Term.app (Term.app a c) (Term.app b c))
  | .app f x => (hstepT f).map (fun f' => Term.app f' x)
  | _ => none

theorem hstepT_sound : ∀ t u, hstepT t = some u → _root_.HeadStep t u := by
  intro t
  induction t with
  | S => intro u h; simp [hstepT] at h
  | K => intro u h; simp [hstepT] at h
  | app f x ihf _ =>
      intro u h
      match f, ihf, h with
      | .app (.app .S a) b, _, h => simp [hstepT] at h; subst h; exact _root_.HeadStep.root a b x
      | .S, _, h => simp [hstepT] at h
      | .K, _, h => simp [hstepT] at h
      | .app .S y, _, h => simp [hstepT] at h
      | .app .K y, _, h => simp [hstepT] at h
      | .app (.app .K z) y, _, h => simp [hstepT] at h
      | .app (.app (.app g z) w) y, ihf, h =>
          simp only [hstepT] at h
          cases e : hstepT (Term.app (Term.app (Term.app g z) w) y) with
          | none => rw [e] at h; simp at h
          | some f' => rw [e] at h; simp at h; subst h; exact _root_.HeadStep.arg x (ihf f' e)

/-- head-reduce to an arity-2 hnf within `fuel` steps. -/
def hnfT : Nat → Term → Option (Term × Term)
  | 0, _ => none
  | fuel + 1, t =>
      match t with
      | .app (.app .S p) q => some (p, q)
      | _ => match hstepT t with
             | some u => hnfT fuel u
             | none => none

theorem hnfT_sound : ∀ n t p q, hnfT n t = some (p, q) →
    _root_.HeadSteps t (Term.app (Term.app Term.S p) q) := by
  intro n
  induction n with
  | zero => intro t p q h; simp [hnfT] at h
  | succ n ih =>
      intro t p q h
      unfold hnfT at h
      split at h
      · injection h with h; injection h with e1 e2; subst e1; subst e2; exact .refl _
      · revert h
        cases e : hstepT t with
        | none => intro h; cases h
        | some u => intro h; exact .tail (hstepT_sound t u e) (ih u p q h)

/-- a Boolean evaluator for `KTD`. -/
def ktdc (fuel : Nat) : Nat → Term → Bool
  | 0, t => kfb t
  | n + 1, t => kfb t && (match hnfT fuel t with
      | some (p, q) => ktdc fuel n p && ktdc fuel n q
      | none => false)

theorem ktdc_sound (fuel : Nat) : ∀ n t, ktdc fuel n t = true → KTD n t := by
  intro n
  induction n with
  | zero => intro t h; exact kfb_sound t h
  | succ n ih =>
      intro t h
      simp only [ktdc, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨kfb_sound t h1, ?_⟩
      cases e : hnfT fuel t with
      | none => rw [e] at h2; simp at h2
      | some pq =>
          obtain ⟨p, q⟩ := pq
          rw [e] at h2; simp only [Bool.and_eq_true] at h2
          exact ⟨p, q, hnfT_sound fuel t p q e, ih p h2.1, ih q h2.2⟩

/-- the champion as a kernel term (the same tree as `champ`). -/
def champT : Term := Term.app (Term.app (Term.app (Term.app Term.S (Term.app Term.S Term.S))
  (Term.app Term.S Term.S)) (Term.app (Term.app Term.S Term.S) (Term.app (Term.app Term.S Term.S)
  (Term.app (Term.app Term.S Term.S) (Term.app Term.S (Term.app Term.S (Term.app Term.S Term.S))))))) Term.S

theorem champT_ofTerm : ofTerm champT = champ := rfl

/-- **Non-vacuity control on kernel terms** (Stage 554 review m1): the champion has `KTD` depth 5. -/
theorem champT_KTD5 : KTD 5 champT := ktdc_sound 200 5 champT (by decide)

/-- Structural control: the same coinductive shape over a step relation extended by an Ω-like constant
(hole ⟶ S hole hole) IS inhabited. So emptiness is not a structural artefact of the definition. -/
inductive XStep : Ctx → Ctx → Prop
  | base {C D : Ctx} : HStep C D → XStep C D
  | omega : XStep hole (app (app S hole) hole)

inductive XSteps : Ctx → Ctx → Prop
  | refl (C : Ctx) : XSteps C C
  | tail {C D E : Ctx} : XStep C D → XSteps D E → XSteps C E

structure XClass (T : Ctx → Prop) : Prop where
  unfold : ∀ t, T t → ∃ p q, XSteps t (app (app S p) q) ∧ T p ∧ T q

theorem XClass_inhabited : XClass (fun t => t = hole) ∧ ∃ t, (fun t => t = hole) t :=
  ⟨⟨fun t ht => ⟨hole, hole, by subst ht; exact .tail .omega (.refl _), rfl, rfl⟩⟩, ⟨hole, rfl⟩⟩

end C92
