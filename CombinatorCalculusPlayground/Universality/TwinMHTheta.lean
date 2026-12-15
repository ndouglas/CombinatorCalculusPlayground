--! # Stage 523: the Θ(X, S) family at the applied hole — X as an inert constant (R64 §1.4)
-- R64 §1.4 settles the MH head-hole instances with the twin pair Θ(X, S) (`TwinSchemas.Θ₁ / Θ₂`, twin law
-- `Θ_app_joinable` for every X) at the applied hole by **two-constant certificates** on
-- D(x) = C[y_i := c₀, y_j := Θ₁(x̂, S)], where x̂ is a `GT` shape in the constant c₁ alone: `c₁` (X symbolic),
-- `S S c₁` (state 13: X = S S v, v symbolic), or a closed term (X concrete). A certificate
-- `certOKH (mp σ s) 0 D(x) ps β` separates, through `TwinElim.lemma2E_0`, the fillings for every V ∈ ClsFH0 s at c₁
-- at once; the glue (substitution commutes with filling, separation on a reduct, Lemma E with Θ's twin law) is
-- `TwinMH`'s.
--
-- * `theta_family_sep` [kernel]: one certificate ⇒ for every `V ∈ ClsFH0 s` (every normal V of state s: K-free,
--   anchored), with X = x̂[c₁ := V], every pair of head-hole fillers `x, x′ ∈ ClsFH0 σ` normal and rh-SUF, and
--   applied-hole fillers τ, τ′ ∈ {Θ₁(X, S), Θ₂(X, S)} (or anything twin with Θ₁(X, S)): `C[x, τ]`, `C[x′, τ′]` not
--   joinable.
-- * `ThCert` / `ThCert.ok` / `ThCert.separates`: the bundle form consumed by the generated `TwinMHThetaCerts*.lean`.
-- * `ThCert.separates_Θ`: the same for normal K-free V directly (`ClsFH0` from normality, `cls_of_normal`), with the
--   Θ₁ / Θ₂ sides; `ThCert.separates_swap`: the other hole labelling.
--
-- Not here: which (placement, σ_i, x̂) carry a certificate and that every normal X falls under one x̂ (R64 §1.4's
-- table facts and coverage, [checked in Python]); the placement list (R62, Python).
import CombinatorCalculusPlayground.Universality.TwinMH

open Term

namespace TwinMH

open C45 (GT)
open TwinRouteH (fillH fillH_steps certOKH ClsH)
open TwinFinalHit (ClsFH0 RhSuf)
open TwinElim (TwinLaw appliedGE occursC constsLE1 mp pair2)
open TwinSchemas (Θ₁ Θ₂)

/-- **substitution commutes with filling, general form** [kernel]: `w` may contain constants. -/
theorem fillH_Dof_gen {i : Nat} {w : GT Nat} (ρ : Nat → Term) :
    ∀ B : GT Nat, fillH ρ (Dof i w B) = fillH (fun k => if k = i then ρ 0 else fillH ρ w) B
  | .S => rfl
  | .c k => by
    show fillH ρ (if k = i then .c 0 else w) = (if k = i then ρ 0 else fillH ρ w)
    split <;> rfl
  | .app f y => by
    show app (fillH ρ (Dof i w f)) (fillH ρ (Dof i w y)) = app (fillH _ f) (fillH _ y)
    rw [fillH_Dof_gen ρ f, fillH_Dof_gen ρ y]

/-- `Θ₁(x̂, S)` over `GT`: `S (S (S S) S) (S x̂ S)`. -/
def ΘG (xg : GT Nat) : GT Nat := .app (.app .S (.app (.app .S (.app .S .S)) .S)) (.app (.app .S xg) .S)

theorem fillH_ΘG (ρ : Nat → Term) (xg : GT Nat) : fillH ρ (ΘG xg) = Θ₁ (fillH ρ xg) S := rfl

/-- the X of a shape `x̂` and a filler `V` of `c₁`. -/
def Xof (xg : GT Nat) (V : Term) : Term := fillH (fun _ => V) xg

theorem fillH_pair2_xg {xg : GT Nat} (hx0 : occursC 0 xg = false) (x V : Term) :
    fillH (pair2 x V) xg = Xof xg V :=
  TwinElim.fillH_congr xg fun k hk => by
    match k, hk with
    | 0, hk => rw [hx0] at hk; cases hk
    | _ + 1, _ => rfl

/-- **the Θ(X, S) family glue theorem** [kernel] (R64 §1.4, review n2). A two-constant certificate at `(σ, s)` on
`Dof i (ΘG x̂) B` (B an S-reduct of C, `c j` only applied in an S-reduct `C′`) separates, for every `V ∈ ClsFH0 s`,
the MH instances `C[x, τ]` vs `C[x′, τ′]` with τ, τ′ twin with `Θ₁(X, S)`, `X = x̂[c₁ := V]`. -/
theorem theta_family_sep {i j σ s : Nat} {C B C' xg : GT Nat} {ps : List (List Bool)} {β : List SpineBottom.Tok}
    (hij : i ≠ j) (hocc : ∀ m, occursC m C = true → m = i ∨ m = j) (hB : C45.GT.Steps C B)
    (hs : C45.GT.Steps C C') (hC' : appliedGE j 1 C' = true) (hx0 : occursC 0 xg = false)
    (hcert : certOKH (mp σ s) 0 (Dof i (ΘG xg) B) ps β = true) {V : Term} (cV : ClsFH0 s V)
    {x x' τ τ' : Term} (cx : ClsFH0 σ x) (cx' : ClsFH0 σ x') (hn : NormalForm x) (hn' : NormalForm x')
    (hsuf : RhSuf x x') (hl : TwinLaw 1 τ (Θ₁ (Xof xg V) S)) (hl' : TwinLaw 1 τ' (Θ₁ (Xof xg V) S)) :
    ¬ Joinable (fillH (hmap i x τ) C) (fillH (hmap i x' τ') C) := by
  have hD := TwinElim.lemma2E_0 cx cx' cV cV hn hn' hsuf hcert
  rw [fillH_Dof_gen, fillH_Dof_gen, fillH_ΘG, fillH_ΘG, fillH_pair2_xg hx0, fillH_pair2_xg hx0] at hD
  have hC : ¬ Joinable (fillH (hmap i x (Θ₁ (Xof xg V) S)) C) (fillH (hmap i x' (Θ₁ (Xof xg V) S)) C) :=
    not_joinable_of_steps hB hD
  intro hj
  exact hC (((hmap_joinable hij hocc hs hC' hl).symm.trans hj).trans (hmap_joinable hij hocc hs hC' hl'))

/-- Θ's sides are twin with `Θ₁(X, S)` (closed law, arity 1; `TwinSchemas.Θ_app_joinable`). -/
theorem Θ₁_law (X : Term) : TwinLaw 1 (Θ₁ X S) (Θ₁ X S) := TwinLaw.refl 1 _
theorem Θ₂_law (X : Term) : TwinLaw 1 (Θ₂ X S) (Θ₁ X S) :=
  TwinElim.TwinLaw.one fun a => (TwinSchemas.Θ_app_joinable X S a).symm

/-- normal pure-S terms are in their state's filler class. -/
theorem cls_of_normal {V : Term} (hk : KFree V) (hn : NormalForm V) : ClsFH0 (HnfAut.st V) V :=
  ⟨hk, SpineHole.anchored_of_normal hk hn, rfl⟩

-- ## Bundles

/-- a Θ-family certificate: context `C` (c₀, c₁), head hole `i`, base paths `bps`, the X-shape `xg` (constants: only
`c₁`), the head-hole state `σ`, the c₁-state `s`, the two-constant certificate (`ps`, `β`) on `Dof i (ΘG xg) B`. -/
structure ThCert where
  C : GT Nat
  i : Nat
  bps : List Nat
  xg : GT Nat
  σ : Nat
  s : Nat
  ps : List Nat
  β : List SpineBottom.Tok

def ThCert.base (e : ThCert) : Option (GT Nat) := TwinRouteH.replayH (decPaths e.bps) e.C

/-- the check: only c₀, c₁ in `C`, `i ≤ 1`, `c₀` not in `xg`, base replay, `c (1 - i)` only applied in `B`, and the
two-constant certificate. -/
def ThCert.ok (e : ThCert) : Bool :=
  constsLE1 e.C && decide (e.i ≤ 1) && !occursC 0 e.xg &&
  match e.base with
  | some B => appliedGE (1 - e.i) 1 B && certOKH (mp e.σ e.s) 0 (Dof e.i (ΘG e.xg) B) (decPaths e.ps) e.β
  | none => false

def thOK (L : List ThCert) : Bool := L.all ThCert.ok

def thNeg (L : List ThCert) : Bool := L.all fun e => !e.ok

/-- **a passing Θ-family certificate separates** [kernel]: for every `V ∈ ClsFH0 e.s`, X = `Xof e.xg V`, head-hole
fillers in `ClsFH0 e.σ` normal and rh-SUF, applied-hole fillers twin with `Θ₁(X, S)`. -/
theorem ThCert.separates {e : ThCert} (h : e.ok = true) {V : Term} (cV : ClsFH0 e.s V) {x x' τ τ' : Term}
    (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x) (hn' : NormalForm x') (hsuf : RhSuf x x')
    (hl : TwinLaw 1 τ (Θ₁ (Xof e.xg V) S)) (hl' : TwinLaw 1 τ' (Θ₁ (Xof e.xg V) S)) :
    ¬ Joinable (fillH (hmap e.i x τ) e.C) (fillH (hmap e.i x' τ') e.C) := by
  simp only [ThCert.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h01, hi⟩, hx0⟩, h2⟩ := h
  split at h2
  · rename_i B hB
    simp only [Bool.and_eq_true] at h2
    have hs := TwinRouteH.replayH_sound _ hB
    exact theta_family_sep (ne_one_sub hi) (occ_of_constsLE1 h01 hi) hs hs h2.1 hx0 h2.2 cV cx cx' hn hn' hsuf hl hl'
  · cases h2

theorem thOK_separates {L : List ThCert} (hL : thOK L = true) {e : ThCert} (he : e ∈ L) {V : Term}
    (cV : ClsFH0 e.s V) {x x' τ τ' : Term} (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x)
    (hn' : NormalForm x') (hsuf : RhSuf x x') (hl : TwinLaw 1 τ (Θ₁ (Xof e.xg V) S))
    (hl' : TwinLaw 1 τ' (Θ₁ (Xof e.xg V) S)) :
    ¬ Joinable (fillH (hmap e.i x τ) e.C) (fillH (hmap e.i x' τ') e.C) :=
  ThCert.separates (List.all_eq_true.mp hL e he) cV cx cx' hn hn' hsuf hl hl'

/-- **the family statement for normal V** [kernel]: Θ₁ / Θ₂ sides of `Θ(X, S)` at the applied hole, any normal K-free
`V` of the certificate's c₁-state. -/
theorem ThCert.separates_Θ {e : ThCert} (h : e.ok = true) {V : Term} (hk : KFree V) (hnV : NormalForm V)
    (hsV : HnfAut.st V = e.s) {x x' : Term} (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x)
    (hn' : NormalForm x') (hsuf : RhSuf x x') (b b' : Bool) :
    ¬ Joinable (fillH (hmap e.i x (if b then Θ₁ (Xof e.xg V) S else Θ₂ (Xof e.xg V) S)) e.C)
      (fillH (hmap e.i x' (if b' then Θ₁ (Xof e.xg V) S else Θ₂ (Xof e.xg V) S)) e.C) := by
  have cV : ClsFH0 e.s V := hsV ▸ cls_of_normal hk hnV
  have law : ∀ c : Bool, TwinLaw 1 (if c then Θ₁ (Xof e.xg V) S else Θ₂ (Xof e.xg V) S) (Θ₁ (Xof e.xg V) S) := by
    intro c; cases c
    · exact Θ₂_law _
    · exact Θ₁_law _
  exact ThCert.separates h cV cx cx' hn hn' hsuf (law b) (law b')

/-- **the other hole labelling** [kernel] (`fillH_swap01`). -/
theorem ThCert.separates_swap {e : ThCert} (h : e.ok = true) {C' : GT Nat} (ho : orientOK e.C C' = true) {V : Term}
    (cV : ClsFH0 e.s V) {x x' τ τ' : Term} (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x)
    (hn' : NormalForm x') (hsuf : RhSuf x x') (hl : TwinLaw 1 τ (Θ₁ (Xof e.xg V) S))
    (hl' : TwinLaw 1 τ' (Θ₁ (Xof e.xg V) S)) :
    ¬ Joinable (fillH (hmap (1 - e.i) x τ) C') (fillH (hmap (1 - e.i) x' τ') C') := by
  simp only [orientOK, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h01, rfl⟩ := ho
  have hi : e.i ≤ 1 := by
    simp only [ThCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  rw [fillH_swap01 hi _ _ h01, fillH_swap01 hi _ _ h01]
  exact ThCert.separates h cV cx cx' hn hn' hsuf hl hl'

/-- `S ∈ ClsFH0 0` (the c₁ filler for concrete X, whose shape has no c₁). -/
theorem cls_S : ClsFH0 0 S := ⟨KFree.S, rfl, rfl⟩

end TwinMH
