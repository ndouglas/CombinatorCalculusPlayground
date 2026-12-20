import CombinatorCalculusPlayground.Universality.TwinEQ
import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R88's Stage 560 prototype): Proposition 3 at arity 2, end to end — free-atom twins at arity 2 have equal states

A K-free normal pair whose copies over free atoms are twins at arity 2 (`TwinKappa.Free.TwinAt 2`) has equal BEKW
states (`prop3_arity2`). No strictness hypothesis: at each column `s` Lemma η (`ARBase.eta`) gives either a common reduct of the one-argument instances or 2-argument S-hnfs on both sides; the
table check `mixCheck` (`decide +kernel`) shows that this, together with equal 2-rows, forces equal states.
Free-atom chains are specialised to closed instances by renaming the atoms to *opaque* constants that are terms
(`GT.Steps.map`) and reading back (`TwinKappa.ev_steps`). Every quantified term is K-free where it is used.
Non-vacuous instance: `prop3_inst` (τᵢ = S twinᵢ with the kernel P1 pair).
-/

namespace R88P3
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN)
open HnfAut (d st allBelow allBelow_spec)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

/-! ## From terms to `GT` and back -/

/-! ## The table check -/

def a2mem (c : Nat) : Bool :=
  (List.range 35).any fun x => (List.range 35).any fun y => d (d 0 x) y == c

def colOK (a b : Nat) : Bool := allBelow 35 fun s => d a s == d b s || (a2mem (d a s) && a2mem (d b s))

def row2Eq (a b : Nat) : Bool := allBelow 35 fun s => allBelow 35 fun t => d (d a s) t == d (d b s) t

/-- distinct states below 34 are separated by the column condition or by the 2-rows. -/
def mixCheck : Bool := allBelow 34 fun a => allBelow 34 fun b => !(colOK a b && row2Eq a b) || a == b

theorem mixCheck_ok : mixCheck = true := by decide +kernel

theorem a2mem_of {c x y : Nat} (hx : x < 35) (hy : y < 35) (h : d (d 0 x) y = c) : a2mem c = true := by
  unfold a2mem
  rw [List.any_eq_true]
  refine ⟨x, List.mem_range.mpr hx, ?_⟩
  rw [List.any_eq_true]
  exact ⟨y, List.mem_range.mpr hy, beq_iff_eq.mpr h⟩

theorem ne_appS (v : Term) : v ≠ Term.app v Term.S := by
  intro h
  have := congrArg leafCount h
  simp only [leafCount] at this
  omega

theorem cnt_one (v τ : Term) : cnt (Term.app v Term.S) (toGT τ ⬝ c v : GT Term) = 0 := by
  show cnt _ (toGT τ) + (if v = Term.app v Term.S then 1 else 0) = 0
  rw [cnt_toGT, if_neg (ne_appS v)]

theorem col_join {τ₁ τ₂ v : Term} {s : Nat} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (kv : KFree v) (hsv : st v = s)
    (hj1 : Join (toGT τ₁ ⬝ c v : GT Term) (toGT τ₂ ⬝ c v)) :
    (d (st τ₁) s == d (st τ₂) s || a2mem (d (st τ₁) s) && a2mem (d (st τ₂) s)) = true := by
  have e := ev_join hj1
  simp only [TwinKappa.ev, ev_toGT k₁, ev_toGT k₂] at e
  have h := HnfAut.st_conv (KFree.app k₁ kv) (KFree.app k₂ kv) e
  change d (st τ₁) (st v) = d (st τ₂) (st v) at h
  rw [hsv] at h
  rw [h, show (d (st τ₂) s == d (st τ₂) s) = true from beq_iff_eq.mpr rfl, Bool.true_or]

theorem col_hnf {τ₁ τ₂ v : Term} {s : Nat} {p₁ q₁ p₂ q₂ : GT Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (kv : KFree v)
    (hsv : st v = s) (a₁ : GT.Steps (toGT τ₁ ⬝ c v) (S ⬝ p₁ ⬝ q₁)) (a₂ : GT.Steps (toGT τ₂ ⬝ c v) (S ⬝ p₂ ⬝ q₂)) :
    (d (st τ₁) s == d (st τ₂) s || a2mem (d (st τ₁) s) && a2mem (d (st τ₂) s)) = true := by
  have e₁ := TwinKappa.ev_steps a₁
  have e₂ := TwinKappa.ev_steps a₂
  simp only [TwinKappa.ev, ev_toGT k₁, ev_toGT k₂] at e₁ e₂
  have s₁ : d (d 0 (st (TwinKappa.ev p₁))) (st (TwinKappa.ev q₁)) = d (st τ₁) (st v) :=
    HnfAut.st_steps (KFree.app k₁ kv) e₁
  have s₂ : d (d 0 (st (TwinKappa.ev p₂))) (st (TwinKappa.ev q₂)) = d (st τ₂) (st v) :=
    HnfAut.st_steps (KFree.app k₂ kv) e₂
  rw [hsv] at s₁ s₂
  rw [a2mem_of (HnfAut.st_lt _) (HnfAut.st_lt _) s₁, a2mem_of (HnfAut.st_lt _) (HnfAut.st_lt _) s₂,
    Bool.and_self, Bool.or_true]

theorem col_of {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (h : TwinAt 2 (toGT τ₁) (toGT τ₂)) :
    colOK (st τ₁) (st τ₂) = true := by
  unfold colOK allBelow
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨kv, hsv⟩ := TwinEQ.rzv_spec (List.mem_range.mp hs)
  generalize TwinEQ.rzv s = v at kv hsv
  have hj := join_inst h v (Term.app v Term.S)
  have z₁ : cnt (Term.app v Term.S) (toGT τ₁ ⬝ c v : GT Term) = 0 := cnt_one v τ₁
  have z₂ : cnt (Term.app v Term.S) (toGT τ₂ ⬝ c v : GT Term) = 0 := cnt_one v τ₂
  rcases eta z₁ z₂ hj with hj1 | ⟨p₁, q₁, p₂, q₂, a₁, a₂, _⟩
  · exact col_join k₁ k₂ kv hsv hj1
  · exact col_hnf k₁ k₂ kv hsv a₁ a₂

theorem row_of {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (h : TwinAt 2 (toGT τ₁) (toGT τ₂)) :
    row2Eq (st τ₁) (st τ₂) = true := by
  unfold row2Eq allBelow
  rw [List.all_eq_true]
  intro s hs
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨ks, hss⟩ := TwinEQ.rzv_spec (List.mem_range.mp hs)
  obtain ⟨kt, hst⟩ := TwinEQ.rzv_spec (List.mem_range.mp ht)
  have e := ev_join (join_inst h (TwinEQ.rzv s) (TwinEQ.rzv t))
  simp only [TwinKappa.ev, ev_toGT k₁, ev_toGT k₂] at e
  have := HnfAut.st_conv (KFree.app (KFree.app k₁ ks) kt) (KFree.app (KFree.app k₂ ks) kt) e
  change d (d (st τ₁) (st (TwinEQ.rzv s))) (st (TwinEQ.rzv t)) =
    d (d (st τ₂) (st (TwinEQ.rzv s))) (st (TwinEQ.rzv t)) at this
  rw [hss, hst] at this
  exact beq_iff_eq.mpr this

/-- **Proposition 3 at arity 2** [kernel]. -/
theorem prop3_arity2 {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂)
    (h : TwinAt 2 (toGT τ₁) (toGT τ₂)) : st τ₁ = st τ₂ := by
  have hc := allBelow_spec (allBelow_spec mixCheck_ok (TwinEQ.st_lt_34 k₁ n₁)) (TwinEQ.st_lt_34 k₂ n₂)
  rw [col_of k₁ k₂ h, row_of k₁ k₂ h] at hc
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  exact hc

/-- non-vacuous instance: τᵢ = S κᵢ (the kernel κ pair, Term level); the GT copies are the `Free` κ terms. -/
theorem toGT_kappa : (toGT TwinKappa.κ₁ : GT Nat) = TwinKappa.Free.κ₁ ∧ (toGT TwinKappa.κ₂ : GT Nat) = TwinKappa.Free.κ₂ :=
  ⟨rfl, rfl⟩

theorem prop3_inst : st (Term.app Term.S TwinKappa.κ₁) = st (Term.app Term.S TwinKappa.κ₂) ∧
    Term.app Term.S TwinKappa.κ₁ ≠ Term.app Term.S TwinKappa.κ₂ := by
  refine ⟨prop3_arity2 (kFree_iff.mp rfl) (kFree_iff.mp rfl)
    (TwinFamilies.nf_SA (TwinKappa.K₁_nf TwinFamilies.nf_S)) (TwinFamilies.nf_SA (TwinKappa.K₂_nf TwinFamilies.nf_S)) ?_,
    fun h => TwinKappa.K_ne_term Term.S (by injection h)⟩
  show Join (S ⬝ toGT TwinKappa.κ₁ ⬝ c 1 ⬝ c 2) (S ⬝ toGT TwinKappa.κ₂ ⬝ c 1 ⬝ c 2)
  rw [toGT_kappa.1, toGT_kappa.2]
  exact ⟨TwinKappa.Free.κN (c 2) ⬝ (c 1 ⬝ c 2),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (TwinKappa.Free.κ₁_app _)),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (TwinKappa.Free.κ₂_app _))⟩

end R88P3
