import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R91's Stage 563 prototype): R88 Proposition 1 (AR ⟺ AR₀), with R56's definitions verbatim

Over `C45.GT Nat`. `R56Twin`, `R56Rel`, `R56Reducible` are the library's transcriptions of R56 (`TwinKappa.Free`).

* `ARRel x y`: `x = C[ρ⃗¹]`, `y = C[ρ⃗²]` for a context `C` over `{S, □}` (C = □ allowed) whose hole pairs are
  **irreducible arity-1 R56 twins** (common normal form after one free atom). **AR** = every closed R56 twin pair is
  `ARRel`-related. **AR₀** = every closed irreducible R56 twin pair is an arity-1 R56 twin.
* `ar0_of_ar` : AR → AR₀ (constructive).
* `ar_nn_of_ar0` : AR₀ → for every closed R56 twin pair, `¬¬ ARRel x y` (constructive; strong induction on size).
  The only non-constructive step of R88's (⇐) is the case split "reducible or not", and R56-reducibility is not
  known to be decidable (not decided here); so in a choice-free setting the conclusion is the double negation
  (classically: AR₀ → AR).
-/

namespace R91P1
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (R56Twin R56Rel R56Reducible appN Normal)

local infixl:100 " ⬝ " => C45.GT.app

/-- R56's twin condition at arity 1. -/
def Twin1 (x y : GT Nat) : Prop :=
  Normal x ∧ Normal y ∧ x ≠ y ∧ ∃ w, Normal w ∧ GT.Steps (appN x 1) w ∧ GT.Steps (appN y 1) w

/-- multi-hole substitution of irreducible arity-1 twin pairs into a context over `{S, □}`. -/
inductive ARRel : GT Nat → GT Nat → Prop
  | leafS : ARRel S S
  | hole {x y : GT Nat} : Twin1 x y → ¬ R56Reducible x y → ARRel x y
  | app {f f' x x' : GT Nat} : ARRel f f' → ARRel x x' → ARRel (f ⬝ x) (f' ⬝ x')

def AR : Prop := ∀ x y, Cl x → Cl y → R56Twin x y → ARRel x y
def AR0 : Prop := ∀ x y, Cl x → Cl y → R56Twin x y → ¬ R56Reducible x y → Twin1 x y

theorem Twin1.r56 {x y : GT Nat} (h : Twin1 x y) : R56Twin x y :=
  let ⟨h1, h2, h3, w, hw, a, b⟩ := h
  ⟨h1, h2, h3, 1, w, hw, a, b⟩

/-- an `ARRel` pair is an `R56Rel b` pair, and `b = false` only for equal terms. -/
theorem ARRel.rel {x y : GT Nat} (h : ARRel x y) : ∃ b, R56Rel b x y ∧ (b = false → x = y) := by
  induction h with
  | leafS => exact ⟨false, .leafS, fun _ => rfl⟩
  | hole ht _ => exact ⟨true, .hole ht.r56, fun e => Bool.noConfusion e⟩
  | app _ _ ihf ihx =>
    obtain ⟨b, hf, ef⟩ := ihf
    obtain ⟨b', hx, ex⟩ := ihx
    refine ⟨b || b', .app hf hx, fun e => ?_⟩
    cases b <;> cases b'
    · rw [ef rfl, ex rfl]
    all_goals exact Bool.noConfusion e

/-- **Proposition 1, (⇒)** [kernel]: AR → AR₀. -/
theorem ar0_of_ar (h : AR) : AR0 := by
  intro x y hx hy ht hirr
  have hne := ht.2.2.1
  cases h x y hx hy ht with
  | leafS => exact absurd rfl hne
  | hole h1 _ => exact h1
  | app hf hx' =>
    rename_i f f' x₀ y₀
    exfalso
    obtain ⟨b, rf, ef⟩ := hf.rel
    obtain ⟨b', rx, ex⟩ := hx'.rel
    cases hb : (b || b') with
    | true => exact hirr ⟨b, b', f, x₀, f', y₀, rfl, rfl, rf, rx, hb⟩
    | false =>
      cases b <;> cases b'
      · exact hne (by rw [ef rfl, ex rfl])
      all_goals exact Bool.noConfusion hb

theorem nn_and {A B : Prop} (ha : ¬¬A) (hb : ¬¬B) : ¬¬(A ∧ B) :=
  fun k => ha fun a => hb fun b => k ⟨a, b⟩

theorem nn_em (A : Prop) : ¬¬(A ∨ ¬A) := fun k => k (Or.inr fun a => k (Or.inl a))

/-- hole pairs of an `R56Rel` below the size bound inherit `¬¬ ARRel` from the induction hypothesis. -/
theorem rel_nn {N : Nat}
    (ih : ∀ x y, sz x + sz y < N → Cl x → Cl y → R56Twin x y → ¬¬ ARRel x y) :
    ∀ {b : Bool} {u v : GT Nat}, R56Rel b u v → sz u + sz v < N → Cl u → Cl v → ¬¬ ARRel u v := by
  intro b u v h
  induction h with
  | leafS => exact fun _ _ _ k => k .leafS
  | hole ht => exact fun hs hu hv => ih _ _ hs hu hv ht
  | app _ _ ihf ihx =>
    intro hs hu hv
    simp only [sz] at hs
    have a := ihf (by omega) hu.1 hv.1
    have b := ihx (by omega) hu.2 hv.2
    exact fun k => nn_and a b fun ⟨p, q⟩ => k (.app p q)

/-- **Proposition 1, (⇐), choice-free form** [kernel]: AR₀ → every closed R56 twin pair is `¬¬ ARRel`. -/
theorem ar_nn_of_ar0 (h0 : AR0) : ∀ N x y, sz x + sz y < N → Cl x → Cl y → R56Twin x y → ¬¬ ARRel x y := by
  intro N
  induction N with
  | zero => intro x y hs; exact absurd hs (Nat.not_lt_zero _)
  | succ N ih =>
    intro x y hs hx hy ht k
    refine nn_em (R56Reducible x y) fun e => ?_
    rcases e with ⟨b, b', f, x₀, f', y₀, e1, e2, rf, rx, _⟩ | hirr
    · subst e1 e2
      simp only [sz] at hs
      have ih' : ∀ x y, sz x + sz y < N → Cl x → Cl y → R56Twin x y → ¬¬ ARRel x y := ih
      have p1 := sz_pos f; have p2 := sz_pos x₀; have p3 := sz_pos f'; have p4 := sz_pos y₀
      have a := rel_nn ih' rf (by omega) hx.1 hy.1
      have b := rel_nn ih' rx (by omega) hx.2 hy.2
      exact nn_and a b fun ⟨p, q⟩ => k (.app p q)
    · exact k (.hole (h0 x y hx hy ht hirr) hirr)

/-- AR₀ → ¬¬ AR-conclusion for every pair (size bound discharged). -/
theorem ar_nn (h0 : AR0) {x y : GT Nat} (hx : Cl x) (hy : Cl y) (ht : R56Twin x y) : ¬¬ ARRel x y :=
  ar_nn_of_ar0 h0 _ x y (Nat.lt_succ_self _) hx hy ht

/-- non-vacuity of the hole-free constructors: `ARRel (S S) (S S)` by `app` over two `leafS` (no hole; the context
`C` is the whole term). Instances with holes are `ARCollapse.ar0_inst` (κ, the `hole` constructor via AR₀). -/
theorem arrel_inst : ARRel (S ⬝ S : GT Nat) (S ⬝ S) := .app .leafS .leafS

end R91P1
