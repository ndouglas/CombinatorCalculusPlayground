--! # Stage 517: the flat route checker — replay, the one-`Y` reading, Lemma C, `certOK_sound`
-- R61 (`docs/rta97-r61-recon-2026-12-14.md` §2, [paper, R61, reviewed once]) in the kernel.
--
-- * **Replay** (`contractAt`, `replay`, `replay_sound`): a list of redex paths (`false` = function, `true` =
--   argument) contracted one after another; every successful replay is a `C45.GT.Steps` reduction (R₀: S-steps,
--   constants inert).
-- * **The one-`Y` reading** (`headOkG`, `anchoredG`, `nodeAtG`, `tokG`, `extractG`): SpineBottom's tokens read on a
--   term over `S` and constants with every constant read as an anchored leaf of BEKW state `σ` (`stG σ`), and a `node`
--   token allowed only on an **S-ended** node (right-spine leaf `S`). This is R61 §2.1 (vis512's reading, final-hit
--   mode; `flatcert.Sg`).
-- * **Lemma C** (`tokG_fill`, `extractG_fill`; R61 §2.2, soundness direction, **shape-free**): for every member `τ` of
--   `ClsFH0 σ` (K-free, anchored, state `σ`; no `S a b` shape) and every `v` (any number of constants), a token read
--   on `v` is read on `fillG τ v` with the filled result. The `node` case is `nodeAt_fillG_of_sEnded` (the S-ended
--   companion of `TwinFinalHit.nodeAt_fillG`); `headOk (fillG τ f)` follows from `headOkG σ f` for every head `f`
--   (for `f = c u` it uses only that `τ` is not `K`).
-- * **The checker** (`certOK`, `certOK_sound`): `certOK σ t ps β` replays `ps` from `t` to `D`, reads `β` on `D` and
--   demands a `Y`-ended result; `certOK_sound` turns a `true` into `XEFH0 σ t` (witness ⟨D, E, β⟩).
-- * **Consumption** (`not_joinable_of_certOK`, `not_joinable_of_certOK_nfTwin1`): with `TwinPair.not_joinable_of_XEFH0`
--   (under rh-SUF) or `TwinOmega.not_joinable_of_XEFH0_nfTwin1` (R56 twin pairs, no rh hypothesis), a certified
--   one-`Y` context separates the two fillings. Instances: `TwinRouteCerts*.lean` (decide-checked certificates).
-- * **New instances** (`isNewAt`, `certsNewOK`, `certsNewOK_sound`): a bundle check that also records in the kernel that
--   each certified term has one `Y`, is H-rejected and is not in P*A at `σ`; `certsPAOK` marks regression bundles of
--   terms already in P*A.
-- * **Non-vacuity** (`kappa_not_joinable_kCtx`): R57's κ (state 23) is separated by an H-rejected context that is not
--   an instance of the P, Spine or P*A theorems (`kCtx_new`); its flat certificate (`kCtx_cert`) is six head
--   reductions followed by `[node 1, nf]`.
--
-- What this does **not** do: C61 itself (every H-rejected one-hole context at a good state has a certificate) stays
-- open; this file turns per-term certificates into kernel facts. Lemma F (flattening) is not needed: the emitted
-- certificates are flat by construction.
import CombinatorCalculusPlayground.Universality.TwinOmega

open Term

namespace TwinRoute

open C45 (Tm Y)
open C43P (fillG)
open SpineBottom (rh nodeAt anchored headOk Tok extract)
open HnfAut (st)
open SpineHole (stG st_fillG)
open TwinFinalHit (ClsFH0 XEFH0 ySpine)

-- ## 1. Replay

/-- contract the S-redex whose root is at the path `p` (`false` = function, `true` = argument). -/
def contractAt : List Bool → Tm → Option Tm
  | [], .app (.app (.app .S a) b) x => some (.app (.app a x) (.app b x))
  | false :: p, .app f x =>
    match contractAt p f with
    | some f' => some (.app f' x)
    | none => none
  | true :: p, .app f x =>
    match contractAt p x with
    | some x' => some (.app f x')
    | none => none
  | _, _ => none

/-- contract the redexes at the paths `ps`, in order. -/
def replay : List (List Bool) → Tm → Option Tm
  | [], t => some t
  | p :: ps, t =>
    match contractAt p t with
    | some u => replay ps u
    | none => none

theorem contractAt_step : ∀ (p : List Bool) {t u : Tm}, contractAt p t = some u → C45.GT.Step t u
  | [], t, u, h => by
    match t, h with
    | .app (.app (.app .S _) _) _, h =>
      simp only [contractAt, Option.some.injEq] at h; subst h; exact .S_red _ _ _
  | false :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAt] at h
      split at h
      · rename_i f' hf
        simp only [Option.some.injEq] at h; subst h
        exact .appL (contractAt_step p hf)
      · cases h
  | true :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAt] at h
      split at h
      · rename_i x' hx
        simp only [Option.some.injEq] at h; subst h
        exact .appR (contractAt_step p hx)
      · cases h

/-- **replay is sound** [kernel]: a successful replay is an R₀ reduction. -/
theorem replay_sound : ∀ (ps : List (List Bool)) {t D : Tm}, replay ps t = some D → C45.GT.Steps t D
  | [], t, D, h => by
    simp only [replay, Option.some.injEq] at h; subst h; exact .refl _
  | p :: ps, t, D, h => by
    simp only [replay] at h
    split at h
    · rename_i u hu
      exact .tail (contractAt_step p hu) (replay_sound ps h)
    · cases h

-- ## 2. The one-`Y` reading

/-- `headOk` with every constant read as an anchored leaf of state `σ` that is not `S` (R61 §2.1). -/
def headOkG (σ : Nat) : Tm → Bool
  | .S => true
  | .c _ => false
  | .app .S _ => true
  | .app (.c b) u => stG σ (.app (.c b) u) == 34
  | .app (.app a b) u => stG σ (.app (.app a b) u) == 34

/-- `anchored` in the one-`Y` reading (a constant leaf counts as anchored). -/
def anchoredG (σ : Nat) : Tm → Bool
  | .S => true
  | .c _ => true
  | .app f x => headOkG σ f && anchoredG σ x

/-- right-spine height. -/
def rhG : Tm → Nat
  | .app _ x => rhG x + 1
  | _ => 0

/-- the right-spine node of height `j` (`SpineBottom.nodeAt` on `Tm`). -/
def nodeAtG (j : Nat) : Tm → Option Tm
  | .app f x => if rhG x + 1 = j then some (.app f x) else nodeAtG j x
  | t => if j = 0 then some t else none

/-- the `node j` token: an S-ended, anchored right-spine node. -/
def tokNodeG (σ : Nat) (j : Nat) (v : Tm) : Option Tm :=
  match nodeAtG j v with
  | some n => if (!ySpine n && anchoredG σ n) = true then some n else none
  | none => none

def tokS1G : Tm → Option Tm
  | .app (.app .S u) _ => some u
  | _ => none

def tokS2G : Tm → Option Tm
  | .app (.app .S _) c => some c
  | _ => none

def tokScG : Tm → Option Tm
  | .app .S c => some c
  | _ => none

def tokNfG (σ : Nat) : Tm → Option Tm
  | .app P _ => if stG σ P = 34 then some P else none
  | _ => none

def tokNaG (σ : Nat) : Tm → Option Tm
  | .app P c => if stG σ P = 34 then some c else none
  | _ => none

/-- a token in the one-`Y` reading at state `σ`. -/
def tokG (σ : Nat) : Tok → Tm → Option Tm
  | .node j => tokNodeG σ j
  | .s1 => tokS1G
  | .s2 => tokS2G
  | .sc => tokScG
  | .nf => tokNfG σ
  | .na => tokNaG σ

/-- a token list in the one-`Y` reading. -/
def extractG (σ : Nat) : List Tok → Tm → Option Tm
  | [], t => some t
  | k :: A, t =>
    match tokG σ k t with
    | some u => extractG σ A u
    | none => none

-- ## 3. Lemma C

/-- an S-ended term keeps its right-spine height under filling. -/
theorem rh_fillG_of_sEnded {τ : Term} : ∀ {v : Tm}, ySpine v = false → rh (fillG τ v) = rhG v
  | .S, _ => rfl
  | .c _, h => by simp [ySpine] at h
  | .app _ x, h => by
    simp only [ySpine] at h
    simp only [fillG, rh, rhG, rh_fillG_of_sEnded (v := x) h]

/-- **the S-ended node lemma** [kernel]: on an S-ended term, `nodeAt` commutes with filling (the companion of
`TwinFinalHit.nodeAt_fillG`, which treats `Y`-ended terms below the filler's height). -/
theorem nodeAt_fillG_of_sEnded {τ : Term} {j : Nat} : ∀ {v n : Tm}, ySpine v = false → nodeAtG j v = some n →
    nodeAt j (fillG τ v) = some (fillG τ n)
  | .S, n, _, h => by
    simp only [nodeAtG] at h
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h; simp [fillG, nodeAt, hj]
    · cases h
  | .c _, _, hs, _ => by simp [ySpine] at hs
  | .app f x, n, hs, h => by
    simp only [ySpine] at hs
    simp only [nodeAtG] at h
    simp only [fillG, nodeAt, rh_fillG_of_sEnded (τ := τ) hs]
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h; simp [hj, fillG]
    · rename_i hj; simp only [hj, if_false]; exact nodeAt_fillG_of_sEnded hs h

/-- a right-spine node has the same right-spine leaf. -/
theorem nodeAtG_ySpine {j : Nat} : ∀ {v n : Tm}, nodeAtG j v = some n → ySpine n = ySpine v
  | .S, n, h => by
    simp only [nodeAtG] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .c _, n, h => by
    simp only [nodeAtG] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .app f x, n, h => by
    simp only [nodeAtG] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [ySpine]; exact nodeAtG_ySpine h

theorem headOk_fillG {σ : Nat} {τ : Term} (c : ClsFH0 σ τ) : ∀ {f : Tm}, headOkG σ f = true →
    headOk (fillG τ f) = true
  | .S, _ => rfl
  | .c _, h => by simp [headOkG] at h
  | .app .S _, _ => rfl
  | .app (.c b) u, h => by
    have h' : stG σ (.app (.c b) u) = 34 := by
      simp only [headOkG] at h; exact beq_iff_eq.mp h
    have e : st (fillG τ (.app (.c b) u)) = 34 := by rw [st_fillG, c.hst, h']
    have hk := c.kf
    simp only [fillG] at e ⊢
    cases τ with
    | S => rfl
    | K => cases hk
    | app a b' => simp only [headOk, e]; rfl
  | .app (.app a b) u, h => by
    have h' : stG σ (.app (.app a b) u) = 34 := by
      simp only [headOkG] at h; exact beq_iff_eq.mp h
    have e : st (fillG τ (.app (.app a b) u)) = 34 := by rw [st_fillG, c.hst, h']
    simp only [fillG] at e ⊢
    simp only [headOk, e]; rfl

theorem anchored_fillG {σ : Nat} {τ : Term} (c : ClsFH0 σ τ) : ∀ {n : Tm}, ySpine n = false →
    anchoredG σ n = true → anchored (fillG τ n) = true
  | .S, _, _ => rfl
  | .c _, hs, _ => by simp [ySpine] at hs
  | .app f x, hs, h => by
    simp only [ySpine] at hs
    simp only [anchoredG, Bool.and_eq_true] at h
    simp only [fillG, anchored, headOk_fillG c h.1, anchored_fillG c hs h.2, Bool.and_self]

/-- **Lemma C** [kernel] (R61 §2.2, soundness direction, shape-free): for every filler of `ClsFH0 σ` and every term
`v`, a token read in the one-`Y` reading is read on the filling, with the filled result. -/
theorem tokG_fill {σ : Nat} {τ : Term} (c : ClsFH0 σ τ) :
    ∀ (k : Tok) {v u : Tm}, tokG σ k v = some u → SpineBottom.tok k (fillG τ v) = some (fillG τ u)
  | .node j, v, u, h => by
    simp only [tokG, tokNodeG] at h
    split at h
    · rename_i n hn
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hv : ySpine v = false := by
          cases e : ySpine v
          · rfl
          · exfalso
            have := nodeAtG_ySpine hn
            rw [e] at this; rw [this] at hc; exact Bool.noConfusion hc.1
        simp only [SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillG_of_sEnded hv hn,
          anchored_fillG c hc.1 hc.2, if_true]
      · cases h
    · cases h
  | .s1, v, u, h => by
    match v, h with
    | .app (.app .S _) _, h =>
      simp only [tokG, tokS1G, Option.some.injEq] at h; subst h
      simp only [fillG, SpineBottom.tok, SpineBottom.tokS1]
  | .s2, v, u, h => by
    match v, h with
    | .app (.app .S _) _, h =>
      simp only [tokG, tokS2G, Option.some.injEq] at h; subst h
      simp only [fillG, SpineBottom.tok, SpineBottom.tokS2]
  | .sc, v, u, h => by
    match v, h with
    | .app .S _, h =>
      simp only [tokG, tokScG, Option.some.injEq] at h; subst h
      simp only [fillG, SpineBottom.tok, SpineBottom.tokSc]
  | .nf, v, u, h => by
    match v, h with
    | .app P _, h =>
      simp only [tokG, tokNfG] at h
      split at h
      · rename_i hP
        simp only [Option.some.injEq] at h; subst h
        have e : st (fillG τ P) = 34 := by rw [st_fillG, c.hst, hP]
        simp only [fillG, SpineBottom.tok, SpineBottom.tokNf, e, if_true]
      · cases h
  | .na, v, u, h => by
    match v, h with
    | .app P _, h =>
      simp only [tokG, tokNaG] at h
      split at h
      · rename_i hP
        simp only [Option.some.injEq] at h; subst h
        have e : st (fillG τ P) = 34 := by rw [st_fillG, c.hst, hP]
        simp only [fillG, SpineBottom.tok, SpineBottom.tokNa, e, if_true]
      · cases h

/-- **Lemma C, token lists** [kernel]. -/
theorem extractG_fill {σ : Nat} {τ : Term} (c : ClsFH0 σ τ) :
    ∀ (β : List Tok) {v u : Tm}, extractG σ β v = some u → extract β (fillG τ v) = some (fillG τ u)
  | [], v, u, h => by
    simp only [extractG, Option.some.injEq] at h; subst h; rfl
  | k :: β, v, u, h => by
    simp only [extractG] at h
    split at h
    · rename_i w hw
      simp only [extract, tokG_fill c k hw]
      exact extractG_fill c β h
    · cases h

-- ## 4. The checker

/-- **the flat route checker** (R61 §2.4): replay `ps` from `t` to `D`, read `β` on `D`, demand a `Y`-ended result. -/
def certOK (σ : Nat) (t : Tm) (ps : List (List Bool)) (β : List Tok) : Bool :=
  match replay ps t with
  | some D =>
    match extractG σ β D with
    | some E => ySpine E
    | none => false
  | none => false

/-- **`certOK` is sound** [kernel]: a certificate gives shape-free final-hit exposure. -/
theorem certOK_sound {σ : Nat} {t : Tm} {ps : List (List Bool)} {β : List Tok} (h : certOK σ t ps β = true) :
    XEFH0 σ t := by
  simp only [certOK] at h
  split at h
  · rename_i D hD
    split at h
    · rename_i E hE
      exact ⟨D, E, β, replay_sound ps hD, h, fun τ c => extractG_fill c β hE⟩
    · cases h
  · cases h

/-- a bundle of certificates: every entry passes. -/
def certsOK (σ : Nat) (L : List (Tm × List (List Bool) × List Tok)) : Bool :=
  L.all fun e => certOK σ e.1 e.2.1 e.2.2

theorem certsOK_sound {σ : Nat} {L : List (Tm × List (List Bool) × List Tok)} (h : certsOK σ L = true) :
    ∀ e ∈ L, XEFH0 σ e.1 := by
  intro e he
  simp only [certsOK, List.all_eq_true] at h
  exact certOK_sound (h e he)

/-- the certified term is a **new** one-`Y` instance at `σ`: it is the embedding of its context (`emb (back t) = t`, so
no `Z` constant), has exactly one `Y`, is H-rejected and is not in P*A at `σ`. -/
def isNewAt (σ : Nat) (t : Tm) : Bool :=
  C45.emb (C45.back t) == t && C45.countY t == 1 && !CertAut.Hacc (C45.back t) && !SpineHole.pA σ t

/-- a bundle of certificates for new instances: every entry passes and is new at `σ`. -/
def certsNewOK (σ : Nat) (L : List (Tm × List (List Bool) × List Tok)) : Bool :=
  L.all fun e => certOK σ e.1 e.2.1 e.2.2 && isNewAt σ e.1

/-- every entry of a `certsNewOK` bundle is the embedding of a one-hole context `C = back t` that is H-rejected, not in
P*A at `σ`, and final-hit exposed. -/
theorem certsNewOK_sound {σ : Nat} {L : List (Tm × List (List Bool) × List Tok)} (h : certsNewOK σ L = true) :
    ∀ e ∈ L, XEFH0 σ e.1 ∧ C45.emb (C45.back e.1) = e.1 ∧ C45.countY e.1 = 1 ∧
      CertAut.Hacc (C45.back e.1) = false ∧ SpineHole.inPStarA σ (C45.back e.1) = false := by
  intro e he
  simp only [certsNewOK, List.all_eq_true] at h
  have h1 := h e he
  simp only [isNewAt, Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hb : C45.emb (C45.back e.1) = e.1 := beq_iff_eq.mp h1.2.1.1.1
  refine ⟨certOK_sound h1.1, hb, beq_iff_eq.mp h1.2.1.1.2, h1.2.1.2, ?_⟩
  show SpineHole.pA σ (C45.emb (C45.back e.1)) = false
  rw [hb]; exact h1.2.2

/-- a bundle of certificates for terms that are **already in P*A** at `σ` (regression data: for these, `XEFH0` was
already derivable from `TwinFinalHit.pA_soundFH`). -/
def certsPAOK (σ : Nat) (L : List (Tm × List (List Bool) × List Tok)) : Bool :=
  L.all fun e => certOK σ e.1 e.2.1 e.2.2 && SpineHole.pA σ e.1

theorem certsPAOK_sound {σ : Nat} {L : List (Tm × List (List Bool) × List Tok)} (h : certsPAOK σ L = true) :
    ∀ e ∈ L, XEFH0 σ e.1 ∧ SpineHole.pA σ e.1 = true := by
  intro e he
  simp only [certsPAOK, List.all_eq_true] at h
  have h1 := h e he
  simp only [Bool.and_eq_true] at h1
  exact ⟨certOK_sound h1.1, h1.2⟩

-- ## 5. Consumption

/-- **a certified context separates every twin pair under rh-SUF** [kernel]. -/
theorem not_joinable_of_certOK {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hsuf : TwinFinalHit.RhSuf τ₁ τ₂)
    {C : Ctx} {ps : List (List Bool)} {β : List Tok} (hc : certOK (st τ₁) (C45.emb C) ps β = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  tp.not_joinable_of_XEFH0 hsuf (certOK_sound hc)

/-- **a certified context separates every R56 twin pair** [kernel] (no rh hypothesis: `rhSuf_of_nfTwin1`). -/
theorem not_joinable_of_certOK_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : C45.GT Nat} (n₁ : NormalForm τ₁)
    (n₂ : NormalForm τ₂) (ne : τ₁ ≠ τ₂) (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂)
    (h : TwinKappa.Free.NfTwin1 x₁ x₂) {C : Ctx} {ps : List (List Bool)} {β : List Tok}
    (hc : certOK (st τ₁) (C45.emb C) ps β = true) : ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  TwinOmega.not_joinable_of_XEFH0_nfTwin1 n₁ n₂ ne h₁ h₂ h (certOK_sound hc)

-- ## 6. Literals for emitted certificates

namespace Lit
/-- `S` -/
abbrev s : Tm := .S
/-- the hole `Y` -/
abbrev y : Tm := .c true
/-- application -/
abbrev a : Tm → Tm → Tm := .app
end Lit

-- ## 7. Non-vacuity: κ separated by a certified context outside P*A

/-- `S (S S) S (S S) (S S □) S`: an H-rejected one-hole context (N = 10) of R59's hv2fix-only list. -/
def kCtx : Ctx := .app (.app (.app (.app (.app .S (.app .S .S)) .S) (.app .S .S)) (.app (.app .S .S) .hole)) .S

/-- its flat certificate at state 23: six reductions at the head of the term, then `[node 1, nf]`. (`kCtx` is one of
R61's 45 N = 10 pairs whose interleaved hv2fix route reduces after a `node` token; the flat certificate performs all
reductions first.) -/
theorem kCtx_cert : certOK 23 (C45.emb kCtx) [[false, false], [false, false], [false], [false], [false], []]
    [.node 1, .nf] = true := by decide +kernel

/-- `kCtx` is H-rejected and not an instance of the P, P (multi-hole), Spine or P*A (state 23) theorems. -/
theorem kCtx_new : CertAut.Hacc kCtx = false ∧ C43P.inP kCtx = false ∧ C43P.inPM kCtx = false ∧
    SpineHole.spineC kCtx = false ∧ SpineHole.inPStarA 23 kCtx = false := by decide

/-- negative checks: the certificate with the wrong node height, or without its last reduction, is rejected. -/
example : certOK 23 (C45.emb kCtx) [[false, false], [false, false], [false], [false], [false], []]
    [.node 2, .nf] = false := by decide +kernel

example : certOK 23 (C45.emb kCtx) [[false, false], [false, false], [false], [false], [false]]
    [.node 1, .nf] = false := by decide +kernel

/-- **κ is separated by `kCtx`** [kernel]: R57's irreducible R56 twin pair κ (state 23) has non-joinable fillings of
a context that is not an instance of the L(H), P, Spine or P*A theorems (`kCtx_new`), via `certOK_sound` and
`rhSuf_of_nfTwin1`. -/
theorem kappa_not_joinable_kCtx : ¬ Joinable (fill kCtx TwinKappa.κ₁) (fill kCtx TwinKappa.κ₂) := by
  have hst : st TwinKappa.κ₁ = 23 := by decide
  exact not_joinable_of_certOK_nfTwin1 TwinOmega.kappa_normal.1 TwinOmega.kappa_normal.2 (by decide)
    TwinKappa.emb_kappa.1 TwinKappa.emb_kappa.2 TwinKappa.Free.kappa_nfTwin1 (hst ▸ kCtx_cert)

end TwinRoute
