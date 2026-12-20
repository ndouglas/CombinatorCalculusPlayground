import CombinatorCalculusPlayground.Universality.TwinKappa

/-!
# Stage 564 (promoted from R90's Stage 562 prototype): Proposition T — the tower sides are pairwise not twins at arity 2

Over `C45.GT Nat`; atoms `b = c 1`, `c = c 2`. Towers `tw n` = t_{n+1} (`tw 0 = S`, `tw (n+1) = S ⬝ tw n`).
The three tower families of the residual: `famA n = S t₂ t_{n+1}`, `famB n = S t₃ t_{n+1}`, `famC n = S t₄ t_{n+1}`.

* `tw_red`: `t_{n+1} u v ⟶* S Gₙ Gₙ₊₁` with `G₀ = u`, `G₁ = v`, `Gₖ₊₂ = Gₖ Gₖ₊₁` (the pair sequence `gp`).
* `redA`, `redB`, `redC`: each `τ b c` reduces to an explicit term `nfA n`, `nfB n`, `nfC n`, which is normal
  (`nfA_normal`, …: atom-headed with normal arguments).
* `distinct`: the nine combinations of families and indices give equal normal forms only for the same family and index
  (`propT`): two distinct tower sides are **not** twins at arity 2.
-/

namespace R90PT
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal nf_S nf_c nf_SAB)

local infixl:100 " ⬝ " => C45.GT.app

/-- towers: `twr90 n = t_{n+1}`. -/
def twr90 : Nat → GT Nat
  | 0 => S
  | n + 1 => S ⬝ twr90 n

/-- the pair sequence `(Gₙ, Gₙ₊₁)` with `G₀ = u`, `G₁ = v`, `Gₖ₊₂ = Gₖ Gₖ₊₁`. -/
def gpr90 (u v : GT Nat) : Nat → GT Nat × GT Nat
  | 0 => (u, v)
  | n + 1 => ((gpr90 u v n).2, (gpr90 u v n).1 ⬝ (gpr90 u v n).2)

theorem gp_shift (u v : GT Nat) : ∀ n, gpr90 u v (n + 1) = gpr90 v (u ⬝ v) n
  | 0 => rfl
  | n + 1 => by
    show (((gpr90 u v (n + 1)).2, (gpr90 u v (n + 1)).1 ⬝ (gpr90 u v (n + 1)).2) : GT Nat × GT Nat) = _
    rw [gp_shift u v n]; rfl

theorem tw_red : ∀ (n : Nat) (u v : GT Nat),
    GT.Steps (twr90 n ⬝ u ⬝ v) (S ⬝ (gpr90 u v n).1 ⬝ (gpr90 u v n).2)
  | 0, _, _ => .refl _
  | n + 1, u, v => by
    rw [gp_shift u v n]
    exact .tail (GT.Step.S_red _ _ _) (tw_red n v (u ⬝ v))

/-! ## Normality -/

/-- atom-headed terms with normal arguments. -/
inductive Neu : GT Nat → Prop
  | atom (a : Nat) : Neu (c a)
  | app {f x : GT Nat} : Neu f → Normal x → Neu (f ⬝ x)

theorem Neu.not_S : ∀ {a b : GT Nat}, ¬ Neu (S ⬝ a ⬝ b) := by
  intro a b h
  cases h with
  | app h1 _ => cases h1 with
    | app h2 _ => cases h2

theorem Neu.normal {t : GT Nat} (h : Neu t) : Normal t := by
  induction h with
  | atom a => exact nf_c a
  | app hf hx ih =>
    intro u s
    cases s with
    | S_red a b z => exact Neu.not_S hf
    | appL s' => exact ih _ s'
    | appR s' => exact hx _ s'

theorem nf_SA {A : GT Nat} (hA : Normal A) : Normal (S ⬝ A) := by
  intro u h
  cases h with
  | appL h => cases h
  | appR h => exact hA _ h

theorem tw_normal : ∀ n, Normal (twr90 n)
  | 0 => nf_S
  | n + 1 => nf_SA (tw_normal n)

theorem Y_normal (n : Nat) : Normal (twr90 n ⬝ c 1) := by
  cases n with
  | zero => exact nf_SA (nf_c 1)
  | succ m => exact nf_SAB (tw_normal m) (nf_c 1)

theorem gp_neu {u v : GT Nat} (hu : Neu u) (hv : Neu v) : ∀ n, Neu (gpr90 u v n).1 ∧ Neu (gpr90 u v n).2
  | 0 => ⟨hu, hv⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := gp_neu hu hv n
    exact ⟨h2, .app h1 h2.normal⟩

/-! ## The three families and their normal forms -/

abbrev bbr90 : GT Nat := c 1
abbrev ccr90 : GT Nat := c 2
abbrev Yr90 (n : Nat) : GT Nat := twr90 n ⬝ bbr90

def famA (n : Nat) : GT Nat := S ⬝ twr90 1 ⬝ twr90 n
def famB (n : Nat) : GT Nat := S ⬝ twr90 2 ⬝ twr90 n
def famC (n : Nat) : GT Nat := S ⬝ twr90 3 ⬝ twr90 n

def Fr90 (n : Nat) : GT Nat × GT Nat := gpr90 bbr90 ccr90 n
def Gr90 (n : Nat) : GT Nat × GT Nat := gpr90 bbr90 (bbr90 ⬝ Yr90 n) n

def nfA (n : Nat) : GT Nat :=
  (Fr90 n).1 ⬝ (bbr90 ⬝ Yr90 n ⬝ ccr90) ⬝ ((Fr90 n).2 ⬝ (bbr90 ⬝ Yr90 n ⬝ ccr90))
def nfB (n : Nat) : GT Nat :=
  bbr90 ⬝ Yr90 n ⬝ ccr90 ⬝ ((Gr90 n).1 ⬝ ccr90 ⬝ ((Gr90 n).2 ⬝ ccr90))
def nfC (n : Nat) : GT Nat :=
  (Gr90 n).1 ⬝ ccr90 ⬝ ((Gr90 n).2 ⬝ ccr90) ⬝ (bbr90 ⬝ Yr90 n ⬝ (S ⬝ (Gr90 n).1 ⬝ (Gr90 n).2) ⬝ ccr90)

theorem one (t u : GT Nat) (h : GT.Step t u) : GT.Steps t u := GT.Steps.single h

theorem redA (n : Nat) : GT.Steps (appN (famA n) 2) (nfA n) := by
  show GT.Steps (S ⬝ (S ⬝ S) ⬝ twr90 n ⬝ bbr90 ⬝ ccr90) _
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.S_red _ _ _)).trans ?_
  refine (GT.Steps.congL (tw_red n bbr90 ccr90)).trans ?_
  exact one _ _ (GT.Step.S_red _ _ _)

theorem redB (n : Nat) : GT.Steps (appN (famB n) 2) (nfB n) := by
  show GT.Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ twr90 n ⬝ bbr90 ⬝ ccr90) _
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.S_red _ _ _)).trans ?_
  refine GT.Steps.congR ?_
  refine (GT.Steps.congL (tw_red n bbr90 (bbr90 ⬝ Yr90 n))).trans ?_
  exact one _ _ (GT.Step.S_red _ _ _)

theorem redC (n : Nat) : GT.Steps (appN (famC n) 2) (nfC n) := by
  show GT.Steps (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ twr90 n ⬝ bbr90 ⬝ ccr90) _
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.appL (GT.Step.S_red _ _ _))).trans ?_
  refine (one _ _ (GT.Step.S_red _ _ _)).trans ?_
  refine GT.Steps.congApp ?_ (GT.Steps.congL (GT.Steps.congR (tw_red n bbr90 (bbr90 ⬝ Yr90 n))))
  exact (GT.Steps.congL (tw_red n bbr90 (bbr90 ⬝ Yr90 n))).trans (one _ _ (GT.Step.S_red _ _ _))

theorem bY_neu (n : Nat) : Neu (bbr90 ⬝ Yr90 n) := .app (.atom 1) (Y_normal n)
theorem bYc_neu (n : Nat) : Neu (bbr90 ⬝ Yr90 n ⬝ ccr90) := .app (bY_neu n) (nf_c 2)

theorem nfA_normal (n : Nat) : Normal (nfA n) := by
  obtain ⟨h1, h2⟩ := gp_neu (.atom 1) (.atom 2) n
  exact (Neu.app (.app h1 (bYc_neu n).normal) (Neu.app h2 (bYc_neu n).normal).normal).normal

theorem nfB_normal (n : Nat) : Normal (nfB n) := by
  obtain ⟨h1, h2⟩ := gp_neu (.atom 1) (bY_neu n) n
  exact (Neu.app (bYc_neu n) (Neu.app (.app h1 (nf_c 2)) (Neu.app h2 (nf_c 2)).normal).normal).normal

theorem nfC_normal (n : Nat) : Normal (nfC n) := by
  obtain ⟨h1, h2⟩ := gp_neu (.atom 1) (bY_neu n) n
  refine (Neu.app (.app (.app h1 (nf_c 2)) (Neu.app h2 (nf_c 2)).normal) ?_).normal
  exact (Neu.app (.app (bY_neu n) (nf_SAB h1.normal h2.normal)) (nf_c 2)).normal

/-! ## Invariants separating the normal forms -/

def hdr90 : GT Nat → GT Nat
  | .app f _ => hdr90 f
  | t => t

def lar90 : GT Nat → GT Nat
  | .app _ x => x
  | t => t

def fnr90 : GT Nat → GT Nat
  | .app f _ => f
  | t => t

/-- the sequence `sₖ = (gp u v k).1` satisfies `sₖ₊₂ = sₖ sₖ₊₁`. -/
theorem gp_fst2 (u v : GT Nat) (k : Nat) :
    (gpr90 u v (k + 2)).1 = (gpr90 u v k).1 ⬝ (gpr90 u v (k + 1)).1 := rfl

theorem gp_snd (u v : GT Nat) (k : Nat) : (gpr90 u v k).2 = (gpr90 u v (k + 1)).1 := rfl

/-- parity facts for a sequence started at two atoms-or-neutral heads `u`, `v`. -/
theorem hd_even (u v : GT Nat) : ∀ m, hdr90 (gpr90 u v (2 * m)).1 = hdr90 u
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, gp_fst2]
    exact hd_even u v m

theorem hd_odd (u v : GT Nat) : ∀ m, hdr90 (gpr90 u v (2 * m + 1)).1 = hdr90 v
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, gp_fst2]
    exact hd_odd u v m

theorem tw_inj : ∀ {n m : Nat}, twr90 n = twr90 m → n = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | n + 1, m + 1, h => by
    injection h with _ h'
    rw [tw_inj h']

theorem Y_inj {n m : Nat} (h : Yr90 n = Yr90 m) : n = m := by
  injection h with h' _
  exact tw_inj h'

/-! ### within each family -/

theorem A_inj {n m : Nat} (h : nfA n = nfA m) : n = m :=
  Y_inj (congrArg (fun t => lar90 (fnr90 (lar90 (lar90 t)))) h)

theorem B_inj {n m : Nat} (h : nfB n = nfB m) : n = m :=
  Y_inj (congrArg (fun t => lar90 (fnr90 (fnr90 t))) h)

theorem C_inj {n m : Nat} (h : nfC n = nfC m) : n = m :=
  Y_inj (congrArg (fun t => lar90 (fnr90 (fnr90 (lar90 t)))) h)

/-! ### across families -/

theorem par : ∀ n : Nat, ∃ k, n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨k, h | h⟩ := par n
    · exact ⟨k, Or.inr (by rw [h])⟩
    · exact ⟨k + 1, Or.inl (by rw [h]; omega)⟩

theorem hdG (u : GT Nat) (hu : hdr90 u = bbr90) (m : Nat) : hdr90 (gpr90 bbr90 u m).1 = bbr90 := by
  obtain ⟨j, rfl | rfl⟩ := par m
  · exact hd_even _ _ j
  · rw [hd_odd]; exact hu

theorem hdB (m : Nat) : hdr90 (nfB m) = bbr90 := rfl

theorem hdlaB (m : Nat) : hdr90 (lar90 (nfB m)) = bbr90 := by
  show hdr90 ((Gr90 m).1 ⬝ ccr90 ⬝ ((Gr90 m).2 ⬝ ccr90)) = bbr90
  simp only [hdr90]
  exact hdG _ rfl m

theorem hdC (m : Nat) : hdr90 (nfC m) = bbr90 := by
  show hdr90 ((Gr90 m).1 ⬝ ccr90 ⬝ ((Gr90 m).2 ⬝ ccr90) ⬝ _) = bbr90
  simp only [hdr90]
  exact hdG _ rfl m

theorem hdlaC (m : Nat) : hdr90 (lar90 (nfC m)) = bbr90 := rfl

theorem hdA_odd (k : Nat) : hdr90 (nfA (2 * k + 1)) = ccr90 := by
  show hdr90 ((Fr90 (2 * k + 1)).1 ⬝ _ ⬝ _) = ccr90
  simp only [hdr90]
  exact hd_odd bbr90 ccr90 k

theorem hdlaA_even (k : Nat) : hdr90 (lar90 (nfA (2 * k))) = ccr90 := by
  show hdr90 ((Fr90 (2 * k)).2 ⬝ _) = ccr90
  simp only [hdr90]
  rw [Fr90, gp_snd]
  exact hd_odd bbr90 ccr90 k

theorem A_ne_B (n m : Nat) : nfA n ≠ nfB m := by
  intro h
  obtain ⟨k, rfl | rfl⟩ := par n
  · have e : hdr90 (lar90 (nfA (2 * k))) = hdr90 (lar90 (nfB m)) := congrArg (fun t => hdr90 (lar90 t)) h
    rw [hdlaA_even, hdlaB] at e
    cases e
  · have e : hdr90 (nfA (2 * k + 1)) = hdr90 (nfB m) := congrArg hdr90 h
    rw [hdA_odd, hdB] at e
    cases e

theorem A_ne_C (n m : Nat) : nfA n ≠ nfC m := by
  intro h
  obtain ⟨k, rfl | rfl⟩ := par n
  · have e : hdr90 (lar90 (nfA (2 * k))) = hdr90 (lar90 (nfC m)) := congrArg (fun t => hdr90 (lar90 t)) h
    rw [hdlaA_even, hdlaC] at e
    cases e
  · have e : hdr90 (nfA (2 * k + 1)) = hdr90 (nfC m) := congrArg hdr90 h
    rw [hdA_odd, hdC] at e
    cases e

theorem B_ne_C (n m : Nat) : nfB n ≠ nfC m := by
  intro h
  have e : Yr90 n = ccr90 := congrArg (fun t => lar90 (fnr90 (fnr90 t))) h
  cases e

/-! ## Proposition T -/

/-- the three tower families, indexed by `i < 3` (`i = 0, 1, 2` ↔ `x = t₂, t₃, t₄`). -/
def sideT : Nat → Nat → GT Nat
  | 0, n => famA n
  | 1, n => famB n
  | _, n => famC n

def nfT : Nat → Nat → GT Nat
  | 0, n => nfA n
  | 1, n => nfB n
  | _, n => nfC n

theorem redT : ∀ (i n : Nat), GT.Steps (appN (sideT i n) 2) (nfT i n) ∧ Normal (nfT i n)
  | 0, n => ⟨redA n, nfA_normal n⟩
  | 1, n => ⟨redB n, nfB_normal n⟩
  | _ + 2, n => ⟨redC n, nfC_normal n⟩

theorem nfT_inj : ∀ {i i' n n' : Nat}, i < 3 → i' < 3 → nfT i n = nfT i' n' → i = i' ∧ n = n'
  | 0, 0, _, _, _, _, h => ⟨rfl, A_inj h⟩
  | 1, 1, _, _, _, _, h => ⟨rfl, B_inj h⟩
  | 2, 2, _, _, _, _, h => ⟨rfl, C_inj h⟩
  | 0, 1, _, _, _, _, h => absurd h (A_ne_B _ _)
  | 0, 2, _, _, _, _, h => absurd h (A_ne_C _ _)
  | 1, 0, _, _, _, _, h => absurd h.symm (A_ne_B _ _)
  | 1, 2, _, _, _, _, h => absurd h (B_ne_C _ _)
  | 2, 0, _, _, _, _, h => absurd h.symm (A_ne_C _ _)
  | 2, 1, _, _, _, _, h => absurd h.symm (B_ne_C _ _)
  | _ + 3, _, _, _, hi, _, _ => absurd hi (by omega)
  | _, _ + 3, _, _, _, hi, _ => absurd hi (by omega)

theorem of_normal {t u : GT Nat} (h : GT.Steps t u) (ht : Normal t) : u = t := by
  cases h with
  | refl => rfl
  | tail s _ => exact absurd s (ht _)

/-- two terms with normal forms `N₁`, `N₂` join only if `N₁ = N₂`. -/
theorem join_nf {t u N₁ N₂ : GT Nat} (h : Join t u) (h₁ : GT.Steps t N₁) (n₁ : Normal N₁)
    (h₂ : GT.Steps u N₂) (n₂ : Normal N₂) : N₁ = N₂ := by
  obtain ⟨w, a, b⟩ := h
  obtain ⟨z₁, x₁, y₁⟩ := GT.Steps.confluence h₁ a
  obtain ⟨z₂, x₂, y₂⟩ := GT.Steps.confluence h₂ b
  rw [of_normal x₁ n₁] at y₁
  rw [of_normal x₂ n₂] at y₂
  obtain ⟨z, p, q⟩ := GT.Steps.confluence y₁ y₂
  exact (of_normal p n₁).symm.trans (of_normal q n₂)

/-- **Proposition T** [kernel]: two tower sides `S tᵢ tⱼ` (i ∈ {2, 3, 4}, j ≥ 1) are twins at arity 2 only
if they are the same term. -/
theorem propT {i i' n n' : Nat} (hi : i < 3) (hi' : i' < 3) (h : TwinAt 2 (sideT i n) (sideT i' n')) :
    i = i' ∧ n = n' :=
  nfT_inj hi hi' (join_nf h (redT i n).1 (redT i n).2 (redT i' n').1 (redT i' n').2)

/-- instance: the smallest members, `S (S S) S`, `S (S (S S)) S`, `S (S (S (S S))) S`, and their normal forms. -/
theorem propT_inst : sideT 0 0 = S ⬝ (S ⬝ S) ⬝ S ∧ sideT 1 0 = S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ∧
    sideT 2 0 = S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ∧
    nfT 0 0 = c 1 ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ c 2) ⬝ (c 2 ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ c 2)) := ⟨rfl, rfl, rfl, rfl⟩

end R90PT
