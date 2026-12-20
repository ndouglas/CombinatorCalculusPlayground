import CombinatorCalculusPlayground.Universality.TwinEQ
import CombinatorCalculusPlayground.Invariants

/-!
# Stage 564 (promoted from R88's Stage 560 prototype): st-EQ for arity-2 twins whose one-argument instances head-normalise to `S p q`

R58 §4.2 / `TwinEQ.st_eq_of_app`: arity-1 twins have equal BEKW states (rows are injective below 34). At arity 2
the row classes {8, 29, 32}, {9, 22}, {10, 23, 24, 25, 33, 34} are not singletons, so the arity-2 twin law alone
does not give equal states. Lemma η of the R88 report [paper]: a pair that is a twin at arity 2 but not at arity 1
has `τᵢ a ⟶* S pᵢ qᵢ` for a free atom `a`, hence `τᵢ v ⟶* S p q` for every closed `v`. With that extra hypothesis
the states are equal (`st_eq_strict2`): the table check `inj2Check` (by `decide +kernel`) says that two states below
34 whose rows send every column into A2 = {d (d 0 x) y} (the states of `S x y` terms) and whose 2-rows agree are
equal. Every quantified term is K-free where it is used (`rzv` realisers, `KFree.app`). Non-vacuous instance at
the parameters where the hypotheses are used: `inst_P1` (τᵢ = `S twinᵢ`, the kernel P1 twin pair, τ₁ ≠ τ₂).
-/

namespace R88ST
open Term
open HnfAut (d st allBelow allBelow_spec)

/-- `c` is the state of some `S x y`. -/
def a2mem (c : Nat) : Bool :=
  (List.range 35).any fun x => (List.range 35).any fun y => d (d 0 x) y == c

/-- every column of row `a` lands in A2. -/
def hnfRow (a : Nat) : Bool := allBelow 35 fun s => a2mem (d a s)

/-- the 2-rows of `a` and `b` agree. -/
def row2Eq (a b : Nat) : Bool := allBelow 35 fun s => allBelow 35 fun t => d (d a s) t == d (d b s) t

/-- distinct states below 34 with all columns in A2 never have equal 2-rows. -/
def inj2Check : Bool :=
  allBelow 34 fun a => allBelow 34 fun b => !(hnfRow a && hnfRow b && row2Eq a b) || a == b

theorem inj2Check_ok : inj2Check = true := by decide +kernel

/-- control: without the A2 condition the 2-rows do not separate (e.g. 23 / 24 share a 2-row). -/
theorem ctl_row2 : row2Eq 23 24 = true ∧ (23 : Nat) ≠ 24 := ⟨by decide +kernel, by decide⟩

theorem a2mem_of {c x y : Nat} (hx : x < 35) (hy : y < 35) (h : d (d 0 x) y = c) : a2mem c = true := by
  unfold a2mem
  rw [List.any_eq_true]
  refine ⟨x, List.mem_range.mpr hx, ?_⟩
  rw [List.any_eq_true]
  exact ⟨y, List.mem_range.mpr hy, beq_iff_eq.mpr h⟩

theorem hnfRow_of {τ : Term} (hk : KFree τ) (h : ∀ v, KFree v → ∃ p q, app τ v ⟶* app (app S p) q) :
    hnfRow (st τ) = true := by
  unfold hnfRow allBelow
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨kv, hsv⟩ := TwinEQ.rzv_spec (List.mem_range.mp hs)
  obtain ⟨p, q, hpq⟩ := h _ kv
  have e : d (d 0 (st p)) (st q) = d (st τ) (st (TwinEQ.rzv s)) := HnfAut.st_steps (KFree.app hk kv) hpq
  rw [hsv] at e
  exact a2mem_of (HnfAut.st_lt p) (HnfAut.st_lt q) e

theorem row2_of {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂)
    (happ : ∀ v w, KFree v → KFree w → Joinable (app (app τ₁ v) w) (app (app τ₂ v) w)) :
    row2Eq (st τ₁) (st τ₂) = true := by
  unfold row2Eq allBelow
  rw [List.all_eq_true]
  intro s hs
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨ks, hss⟩ := TwinEQ.rzv_spec (List.mem_range.mp hs)
  obtain ⟨kt, hst⟩ := TwinEQ.rzv_spec (List.mem_range.mp ht)
  have h := HnfAut.st_conv (KFree.app (KFree.app k₁ ks) kt) (KFree.app (KFree.app k₂ ks) kt)
    (happ (TwinEQ.rzv s) (TwinEQ.rzv t) ks kt)
  change d (d (st τ₁) (st (TwinEQ.rzv s))) (st (TwinEQ.rzv t)) =
    d (d (st τ₂) (st (TwinEQ.rzv s))) (st (TwinEQ.rzv t)) at h
  rw [hss, hst] at h
  exact beq_iff_eq.mpr h

/-- **st-EQ for arity-2 twins with S p q instances** [kernel]. -/
theorem st_eq_strict2 {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂)
    (happ : ∀ v w, KFree v → KFree w → Joinable (app (app τ₁ v) w) (app (app τ₂ v) w))
    (h₁ : ∀ v, KFree v → ∃ p q, app τ₁ v ⟶* app (app S p) q)
    (h₂ : ∀ v, KFree v → ∃ p q, app τ₂ v ⟶* app (app S p) q) : st τ₁ = st τ₂ := by
  have hc := allBelow_spec (allBelow_spec inj2Check_ok (TwinEQ.st_lt_34 k₁ n₁)) (TwinEQ.st_lt_34 k₂ n₂)
  rw [hnfRow_of k₁ h₁, hnfRow_of k₂ h₂, row2_of k₁ k₂ happ] at hc
  simpa using hc

/-- non-vacuous instance: τᵢ = `S twinᵢ` with the kernel P1 twin pair (`C43P.tp_P1`); τ₁ ≠ τ₂. -/
theorem inst_P1 : st (app S twin₁) = st (app S twin₂) := by
  have tp := C43P.tp_P1
  refine st_eq_strict2 (KFree.app KFree.S tp.k₁) (KFree.app KFree.S tp.k₂)
    (noStep_app_S_of_normal tp.n₁) (noStep_app_S_of_normal tp.n₂) ?_
    (fun v _ => ⟨_, _, Steps.refl _⟩) (fun v _ => ⟨_, _, Steps.refl _⟩)
  intro v w _ _
  obtain ⟨x, h1, h2⟩ := tp.app w
  exact ⟨app x (app v w), Steps.tail (Step.S_red _ _ _) (Steps.congL h1),
    Steps.tail (Step.S_red _ _ _) (Steps.congL h2)⟩

theorem inst_P1_ne : app S twin₁ ≠ app S twin₂ := fun h => C43P.tp_P1.ne (by injection h)

end R88ST
