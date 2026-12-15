--! # Stage 523: the MH head-hole glue theorem (D-level one-Y certificate ⇒ two-differing-hole separation)
-- R64 (`docs/rta97-r64-recon-2026-12-15.md` §1.2–§1.5, review n2) closes the 292 uncertified head-hole instances of
-- R63 by **one-Y certificates on the derived context** D = C[y_i := y, y_j := τ_d] (τ_d a twin side), checked by
-- `certOKH (fun _ => σ_i) 0 D ps β`. Two glue steps between such a certificate and the MH instance on C were not in
-- the kernel; this file closes both:
--
-- * **substitution commutes with filling** (`Dof`, `fillH_Dof`): D is computed from C (or a recorded S-reduct B of C)
--   by `Dof i w B` (head hole `c i ↦ c 0`, every other constant ↦ the closed `w = emb τ_d`), and the uniform filling of
--   D by `x` is the two-hole filling `hmap i x τ_d` of B;
-- * **the base is a reduct of C** (`not_joinable_of_steps`): a separation on any S-reduct B of C (e.g. its R₀ normal
--   form, R62's base for 12 placements) is a separation on C (Church–Rosser).
--
-- **`mh_headhole_sep`** [kernel]: a D-level one-Y certificate at σ, head-hole fillers `x, x′ ∈ ClsFH0 σ` normal and
-- rh-SUF, applied-hole fillers `τ, τ′` each twin (arity k, closed law `TwinElim.TwinLaw`) with the inserted side τ_d,
-- the applied hole occurring only applied (≥ k arguments) in a recorded reduct C′ of C ⇒ `C[x, τ]` and `C[x′, τ′]`
-- are not joinable. Ingredients: `TwinRouteH.not_joinable_of_certOKH`, `TwinElim.lemmaE_occ`, `fillH_steps`, CR.
-- **`MHCert`** bundles (C, i, base paths, w, σ, ps, β) with a Boolean check `MHCert.ok` (only c₀, c₁ in C; replay
-- to B; `appliedGE (1 - i) 1 B`; `certOKH` on `Dof i w B`) consumed by the generated `TwinMHCerts*.lean`
-- (`MHCert.separates`). Redex paths are stored as binary numerals (`decPath`; leading 1 bit, then the path).
--
-- **Non-vacuity** (`Ex`): P1 = Θ(S, S) at both holes of `S S S (S y₁) (y₀ (S S))` at σ_i = 24 (a widened R64 instance at
-- the map (24, 24), uncertified by R62's Python verdict; the theorem does not depend on that): `C[twin₁, twin₁]` vs
-- `C[twin₂, twin₂]` not joinable, entirely in the kernel (the
-- twin law is `TwinSchemas.Θ_app_joinable`).
--
-- Not here: the placement list and the certified / uncertified map sets (R62's Python verdict); twin laws of census
-- pairs other than Θ(X, S), κ (Python, R63 §2.2); `ClsFH0` / normality / rh-SUF of census fillers (hypotheses).
import CombinatorCalculusPlayground.Universality.TwinElim
import CombinatorCalculusPlayground.Universality.TwinSchemas

open Term

namespace TwinMH

open C45 (GT)
open TwinRouteH (fillH fillH_steps certOKH ClsH)
open TwinFinalHit (ClsFH0 RhSuf)
open TwinElim (TwinLaw appliedGE occursC constsLE1)

-- ## 1. The twin law: reflexive, symmetric

theorem TwinLaw.refl (k : Nat) (τ : Term) : TwinLaw k τ τ :=
  fun _ _ => Joinable.of_steps (Steps.refl _)

theorem TwinLaw.symm {k : Nat} {τ τ' : Term} (h : TwinLaw k τ τ') : TwinLaw k τ' τ :=
  fun as hl => (h as hl).symm

-- ## 2. The derived context and substitution

/-- the two-hole filler map: `c i ↦ x`, every other constant `↦ z`. -/
def hmap (i : Nat) (x z : Term) : Nat → Term := fun k => if k = i then x else z

/-- **the derived context** `Dof i w B`: the head hole `c i` becomes the one-Y constant `c 0`, every other constant
becomes the closed term `w` (the inserted twin side). -/
def Dof (i : Nat) (w : GT Nat) : GT Nat → GT Nat
  | .S => .S
  | .c k => if k = i then .c 0 else w
  | .app f x => .app (Dof i w f) (Dof i w x)

/-- **substitution commutes with filling** [kernel]: the uniform filling of `Dof i w B` by `x` is the two-hole filling
`hmap i x τ` of `B`, for `w` the embedding of `τ`. -/
theorem fillH_Dof {i : Nat} {w : GT Nat} {τ : Term} (hw : TwinKappa.emb τ = some w) (x : Term) :
    ∀ B : GT Nat, fillH (fun _ => x) (Dof i w B) = fillH (hmap i x τ) B
  | .S => rfl
  | .c k => by
    show fillH (fun _ => x) (if k = i then .c 0 else w) = hmap i x τ k
    simp only [hmap]
    split
    · rfl
    · exact TwinElim.fillH_emb _ hw
  | .app f y => by
    show app (fillH (fun _ => x) (Dof i w f)) (fillH (fun _ => x) (Dof i w y)) = app (fillH _ f) (fillH _ y)
    rw [fillH_Dof hw x f, fillH_Dof hw x y]

-- ## 3. Separation on a reduct is separation on the context

/-- **reducts** [kernel]: if the fillings of an S-reduct `B` of `C` are not joinable, neither are those of `C`
(`fillH_steps`, Church–Rosser through `Joinable.trans`). -/
theorem not_joinable_of_steps {ρ ρ' : Nat → Term} {C B : GT Nat} (hB : C45.GT.Steps C B)
    (h : ¬ Joinable (fillH ρ B) (fillH ρ' B)) : ¬ Joinable (fillH ρ C) (fillH ρ' C) := fun hj =>
  h (((Joinable.of_steps (fillH_steps hB)).symm.trans hj).trans (Joinable.of_steps (fillH_steps hB)))

-- ## 4. The glue theorem

/-- **Lemma E at the applied hole for `hmap`** [kernel]: with only the constants `i`, `j` in `C`, changing the
`j`-filler between twins (closed law at arity `k`, `j` only applied in a reduct `C′`) keeps the fillings joinable. -/
theorem hmap_joinable {i j k : Nat} {C C' : GT Nat} (hij : i ≠ j) (hocc : ∀ m, occursC m C = true → m = i ∨ m = j)
    (hs : C45.GT.Steps C C') (hC' : appliedGE j k C' = true) {x τ τ' : Term} (hl : TwinLaw k τ τ') :
    Joinable (fillH (hmap i x τ) C) (fillH (hmap i x τ') C) := by
  have hji : (j = i) = False := propext ⟨fun h => hij h.symm, False.elim⟩
  refine TwinElim.lemmaE_occ hs hC' ?_ ?_
  · simp only [hmap, hji, if_false]; exact hl
  · intro m hm hmo
    rcases hocc m hmo with h | h
    · subst h; simp only [hmap, if_true]
    · exact absurd h hm

/-- **The MH head-hole glue theorem** [kernel] (R64 §1.2 / §1.4, review n2). `C` has only the constants `i` (head
hole) and `j` (applied hole); `B` is an S-reduct of `C` (`C` itself, or its R₀ normal form); `C′` is an S-reduct of
`C` in which `c j` occurs only applied (≥ `k` arguments); `w` embeds the inserted twin side `τd`; the one-Y
certificate on `D = Dof i w B` passes at σ. Then for head-hole fillers `x, x′ ∈ ClsFH0 σ`, normal and rh-SUF, and
applied-hole fillers `τ, τ′` each twin with `τd` at arity `k`, `C[x, τ]` and `C[x′, τ′]` are not joinable. -/
theorem mh_headhole_sep {i j k σ : Nat} {C B C' w : GT Nat} {ps : List (List Bool)} {β : List SpineBottom.Tok}
    {x x' τ τ' τd : Term} (hij : i ≠ j) (hocc : ∀ m, occursC m C = true → m = i ∨ m = j)
    (hB : C45.GT.Steps C B) (hs : C45.GT.Steps C C') (hC' : appliedGE j k C' = true)
    (hw : TwinKappa.emb τd = some w) (hl : TwinLaw k τ τd) (hl' : TwinLaw k τ' τd)
    (hcert : certOKH (fun _ => σ) 0 (Dof i w B) ps β = true)
    (cx : ClsFH0 σ x) (cx' : ClsFH0 σ x') (hn : NormalForm x) (hn' : NormalForm x') (hsuf : RhSuf x x') :
    ¬ Joinable (fillH (hmap i x τ) C) (fillH (hmap i x' τ') C) := by
  have hD : ¬ Joinable (fillH (fun _ => x) (Dof i w B)) (fillH (fun _ => x') (Dof i w B)) :=
    TwinRouteH.not_joinable_of_certOKH (σ := fun _ => σ) (j := 0) (fun _ => cx) (fun _ => cx') hn hn' hsuf hcert
  rw [fillH_Dof hw, fillH_Dof hw] at hD
  have hC : ¬ Joinable (fillH (hmap i x τd) C) (fillH (hmap i x' τd) C) := not_joinable_of_steps hB hD
  intro hj
  exact hC (((hmap_joinable hij hocc hs hC' hl).symm.trans hj).trans (hmap_joinable hij hocc hs hC' hl'))

/-- only `c₀`, `c₁` in `C` and `i ≤ 1`: the occurring constants are `i` and `1 - i`. -/
theorem occ_of_constsLE1 {C : GT Nat} {i : Nat} (h01 : constsLE1 C = true) (hi : i ≤ 1) :
    ∀ m, occursC m C = true → m = i ∨ m = 1 - i := by
  intro m hm
  have := TwinElim.constsLE1_occ h01 hm
  omega

theorem ne_one_sub {i : Nat} (hi : i ≤ 1) : i ≠ 1 - i := by omega

/-- `hmap 0` is `TwinElim.pair2` (head hole `c₀`). -/
theorem hmap_zero (x z : Term) : hmap 0 x z = TwinElim.pair2 x z := by
  funext k
  cases k <;> rfl

/-- `hmap 1` agrees with `pair2 z x` on two-constant contexts (head hole `c₁`). -/
theorem fillH_hmap_one {C : GT Nat} (h01 : constsLE1 C = true) (x z : Term) :
    fillH (hmap 1 x z) C = fillH (TwinElim.pair2 z x) C :=
  TwinElim.fillH_congr C fun m hm => by
    have hle := TwinElim.constsLE1_occ h01 hm
    match m, hle with
    | 0, _ => rfl
    | 1, _ => rfl

-- ## 5. Certificate bundles

/-- the redex path encoded by a binary numeral: a leading 1 bit, then the path bits (`true` = 1), most significant
first; `fuel` bounds the length. -/
def decPathAux : Nat → Nat → List Bool → List Bool
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n ≤ 1 then acc else decPathAux fuel (n / 2) ((n % 2 == 1) :: acc)

/-- decode one redex path (paths up to 64 bits). -/
def decPath (n : Nat) : List Bool := decPathAux 64 n []

/-- decode a list of redex paths. -/
def decPaths (L : List Nat) : List (List Bool) := L.map decPath

/-- a D-level MH certificate: context `C` (constants c₀, c₁), head hole `i`, base paths `bps` (`C ⟶* B`; empty for
`B = C`), the inserted twin side `w` (closed), the head-hole state `σ`, the one-Y certificate (`ps`, `β`) on
`Dof i w B`. -/
structure MHCert where
  C : GT Nat
  i : Nat
  bps : List Nat
  w : GT Nat
  σ : Nat
  ps : List Nat
  β : List SpineBottom.Tok

/-- the derived base `B` (replay of `bps` from `C`). -/
def MHCert.base (e : MHCert) : Option (GT Nat) := TwinRouteH.replayH (decPaths e.bps) e.C

/-- the certificate's check: only c₀, c₁ in `C`, `i ≤ 1`, `bps` replays to `B`, `c (1 - i)` only applied in `B`, and
the one-Y certificate passes on `Dof i w B`. -/
def MHCert.ok (e : MHCert) : Bool :=
  constsLE1 e.C && decide (e.i ≤ 1) &&
  match e.base with
  | some B => appliedGE (1 - e.i) 1 B && certOKH (fun _ => e.σ) 0 (Dof e.i e.w B) (decPaths e.ps) e.β
  | none => false

/-- every certificate of the bundle passes. -/
def mhOK (L : List MHCert) : Bool := L.all MHCert.ok

/-- every entry of the bundle fails (negative controls). -/
def mhNeg (L : List MHCert) : Bool := L.all fun e => !e.ok

theorem mhOK_mem {L : List MHCert} (h : mhOK L = true) {e : MHCert} (he : e ∈ L) : e.ok = true :=
  List.all_eq_true.mp h e he

/-- **a passing D-level certificate separates its MH instances** [kernel] (`mh_headhole_sep` at the bundle's data,
arity 1): head-hole fillers in `ClsFH0 e.σ`, normal, rh-SUF; applied-hole fillers twin (arity 1) with the inserted
side `τd` (`emb τd = some e.w`). -/
theorem MHCert.separates {e : MHCert} (h : e.ok = true) {x x' τ τ' τd : Term} (hw : TwinKappa.emb τd = some e.w)
    (hl : TwinLaw 1 τ τd) (hl' : TwinLaw 1 τ' τd) (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x)
    (hn' : NormalForm x') (hsuf : RhSuf x x') :
    ¬ Joinable (fillH (hmap e.i x τ) e.C) (fillH (hmap e.i x' τ') e.C) := by
  simp only [MHCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h01, hi⟩, h2⟩ := h
  split at h2
  · rename_i B hB
    simp only [Bool.and_eq_true] at h2
    have hs := TwinRouteH.replayH_sound _ hB
    exact mh_headhole_sep (ne_one_sub hi) (occ_of_constsLE1 h01 hi) hs hs h2.1 hw hl hl' h2.2 cx cx' hn hn' hsuf
  · cases h2

/-- **bundle form** [kernel]. -/
theorem mhOK_separates {L : List MHCert} (hL : mhOK L = true) {e : MHCert} (he : e ∈ L) {x x' τ τ' τd : Term}
    (hw : TwinKappa.emb τd = some e.w) (hl : TwinLaw 1 τ τd) (hl' : TwinLaw 1 τ' τd) (cx : ClsFH0 e.σ x)
    (cx' : ClsFH0 e.σ x') (hn : NormalForm x) (hn' : NormalForm x') (hsuf : RhSuf x x') :
    ¬ Joinable (fillH (hmap e.i x τ) e.C) (fillH (hmap e.i x' τ') e.C) :=
  MHCert.separates (mhOK_mem hL he) hw hl hl' cx cx' hn hn' hsuf

-- ## 6. Relabelling the holes

/-- exchange the constants `c₀`, `c₁`. -/
def swap01 : GT Nat → GT Nat
  | .S => .S
  | .c k => .c (1 - k)
  | .app f x => .app (swap01 f) (swap01 x)

/-- **relabelling** [kernel]: on a two-constant context, the filling of the hole-exchanged context with head hole
`1 - i` is the filling of the original with head hole `i`. -/
theorem fillH_swap01 {i : Nat} (hi : i ≤ 1) (x z : Term) :
    ∀ {C : GT Nat}, constsLE1 C = true → fillH (hmap (1 - i) x z) (swap01 C) = fillH (hmap i x z) C
  | .S, _ => rfl
  | .c k, h => by
    have hk : k ≤ 1 := of_decide_eq_true h
    show hmap (1 - i) x z (1 - k) = hmap i x z k
    simp only [hmap]
    by_cases hki : k = i
    · rw [if_pos (by omega : 1 - k = 1 - i), if_pos hki]
    · rw [if_neg (by omega : ¬ 1 - k = 1 - i), if_neg hki]
  | .app f y, h => by
    simp only [constsLE1, Bool.and_eq_true] at h
    show app (fillH _ (swap01 f)) (fillH _ (swap01 y)) = app (fillH _ f) (fillH _ y)
    rw [fillH_swap01 hi x z h.1, fillH_swap01 hi x z h.2]

/-- an orientation row: the context `C'` is the hole exchange of the bundle context `C`. -/
def orientOK (C C' : GT Nat) : Bool := constsLE1 C && decide (swap01 C = C')

/-- **the other orientation** [kernel]: a separation of the bundle context transfers to its hole exchange. -/
theorem separates_swap {e : MHCert} (h : e.ok = true) {C' : GT Nat} (ho : orientOK e.C C' = true)
    {x x' τ τ' τd : Term} (hw : TwinKappa.emb τd = some e.w) (hl : TwinLaw 1 τ τd) (hl' : TwinLaw 1 τ' τd)
    (cx : ClsFH0 e.σ x) (cx' : ClsFH0 e.σ x') (hn : NormalForm x) (hn' : NormalForm x') (hsuf : RhSuf x x') :
    ¬ Joinable (fillH (hmap (1 - e.i) x τ) C') (fillH (hmap (1 - e.i) x' τ') C') := by
  simp only [orientOK, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h01, rfl⟩ := ho
  have hi : e.i ≤ 1 := by
    simp only [MHCert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  rw [fillH_swap01 hi _ _ h01, fillH_swap01 hi _ _ h01]
  exact MHCert.separates h hw hl hl' cx cx' hn hn' hsuf

-- ## 7. Non-vacuity

namespace Ex

open TwinSchemas (Θ₁ Θ₂)

/-- `S S S (S y₁) (y₀ (S S))`: head hole `y₁`, applied hole `y₀` (a derived R62 placement). -/
def C1 : GT Nat := .app (.app (.app (.app .S .S) .S) (.app .S (.c 1))) (.app (.c 0) (.app .S .S))

theorem twin₁_eq : twin₁ = Θ₁ S S := rfl
theorem twin₂_eq : twin₂ = Θ₂ S S := rfl

/-- the embedding of P1's first side `S (S (S S) S) (S S S)`. -/
def wP1 : GT Nat := .app (.app .S (.app (.app .S (.app .S .S)) .S)) (.app (.app .S .S) .S)

theorem emb_twin₁ : TwinKappa.emb twin₁ = some wP1 := rfl

theorem P1_law : TwinLaw 1 twin₂ twin₁ :=
  TwinElim.TwinLaw.one fun a => (TwinSchemas.Θ_app_joinable S S a).symm

/-- R64's widened certificate (pair P1, side 0, σ_i = 24; the map (24, 24) is uncertified for this placement by R62's
Python verdict). -/
def e1 : MHCert := ⟨C1, 1, [], wP1, 24,
  [2, 1, 1, 6, 12, 12, 6, 6, 6, 3], [.na, .na, .na, .s1]⟩

theorem e1_ok : e1.ok = true := by decide +kernel

/-- **non-vacuity of the glue theorem** [kernel]: P1's sides at both holes of `S S S (S y₁) (y₀ (S S))` (head hole
`y₁` at state 24; the map (24, 24) is uncertified for the inert reading by R62's Python verdict, not used here): not
joinable. Every ingredient is in the kernel,
including P1's twin law. -/
theorem C1_P1_P1 : ¬ Joinable (fillH (hmap 1 twin₁ twin₁) C1) (fillH (hmap 1 twin₂ twin₂) C1) :=
  MHCert.separates e1_ok emb_twin₁ (TwinLaw.refl 1 _) P1_law TwinElim.Ex.cls_twin₁ TwinElim.Ex.cls_twin₂
    C43P.tp_P1.n₁ C43P.tp_P1.n₂ TwinElim.Ex.P1_rhSuf

end Ex

end TwinMH
