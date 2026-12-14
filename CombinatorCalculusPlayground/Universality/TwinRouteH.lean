--! # Stage 519: the heterogeneous route — Lemma C^H, certificates for several constants, Lemma P^H, σ-persistence
-- R62 (`docs/rta97-r62-recon-2026-12-14.md` §3.1, [paper, R62, reviewed once]) in the kernel, on terms
-- `C45.GT α` over `S` and inert constants `c i` (`α = Nat` is the R62 setting; `α = Bool` is `TwinRoute`'s `Tm`).
--
-- * **Heterogeneous data**: a state map `σ : α → Nat` and a filler map `τ : α → Term`. `fillH τ` fills `c i` with
--   `τ i`; `stH σ` reads `c i` as state `σ i`; `st_fillH`. `ClsH σ τ :≡ ∀ i, ClsFH0 (σ i) (τ i)` (K-free, anchored,
--   state `σ i`; no shape).
-- * **The heterogeneous reading** (`headOkH`, `anchoredH`, `nodeAtH`, `tokH`, `extractH`): `TwinRoute`'s one-`Y`
--   reading with `stG σ` replaced by `stH σ`. Uniform agreement (`tokH_uniform`, `extractH_uniform`,
--   `fillH_uniform`, `replayH_eq`): on `Tm` with constant maps it *is* `TwinRoute`'s reading.
-- * **Lemma C^H** (`tokH_fill`, `extractH_fill`): for every `τ` with `ClsH σ τ`, a token read on `v` is read on
--   `fillH τ v` with the filled result.
-- * **Corollary C^H** (`XEFH0H`, `certOKH`, `certOKH_sound`): a certificate (replay + `extractH` + a result whose
--   right-spine constant is `c j`) gives heterogeneous final-hit exposure **at the constant `j`**: the final hit reads
--   only `τ j`'s right spine (`nodeAt_fillH`).
-- * **Lemma S^H** (`not_joinable_of_XEFH0H`): exposure at `j` separates `fillH τ t` from `fillH τ' t` whenever both
--   filler maps are in `ClsH σ`, `τ j`, `τ' j` are normal and rh-SUF holds for `(τ j, τ' j)`; the other constants'
--   fillers may differ arbitrarily (inside their classes).
-- * **Lemma P^H** (`nodeAt_fillH_cEnded`, `tokNode_fillH_cEnded`): a `c i`-ended anchored node at height `j` of `v`
--   is the node at height `j + rh (τ i)` of `fillH τ v`; route form (`extractPH_fill`): the extended reading
--   `tokPH` (a `node` token on any anchored node) is read on the filling by the lifted route `liftRoute σ τ β v`
--   (α⁺_τ: each constant-ended `node j` raised by `rh` of the filler of the current term's right-spine constant).
-- * **σ-persistence** (`extractH_persist`, `extractG_persist`): R62 §3.1's open item, **proved**: if every `σ i < 35`,
--   a token route read on `D` in the heterogeneous reading is read on every S-reduct `E` of `D` (constants inert),
--   and the result on `E` is an S-reduct of the result on `D`. The proof is `SpineBottom.extract_persist` with `st`
--   replaced by `stH σ`: `stH σ` is a reduction invariant (`HnfAut.model`), state 34 is never `S a b` (`hnf2`), so
--   anchored terms only step inside heads and arguments. The right-spine leaf is itself a reduction invariant
--   (`spineC_steps`), so a certificate on any reduct is one on every further reduct (`extractH_persist_final`).
--
-- * **Uniform specialisation** (`fillH_toCtx`, `liftRoute_congr`, `extractPH_fill_ctx`, `not_joinable_multi`): R57's
--   Lemma P multi-hole step in its `Ctx` form (one lifted route reads both sides of an equal-height pair); uniform
--   links to `TwinRoute` at the certificate and exposure level (`certOK_of_certOKH`, `XEFH0_of_XEFH0H`).
--
-- Not here: C61^H (every H-rejected multi-hole context has a certificate where it can), the head-hole contexts
-- (applied-hole elimination), and R57's Lemma P as a whole: the assembly of its step (2) (common reduct by
-- confluence, route append in the extended reading, the persistent image of the atom), the use of `joinable_of_Hacc`
-- in steps (3)–(4), consequence (a), and the identification of the C49 descent's children with `tokPH` routes are
-- [paper sketch, R57].
import CombinatorCalculusPlayground.Universality.TwinRoute

open Term

namespace TwinRouteH

open C45 (GT Tm)
open SpineBottom (rh nodeAt anchored headOk Tok extract)
open HnfAut (st d)
open TwinFinalHit (ClsFH0 RhSuf)

variable {α : Type}

-- ## 1. Fillings and states

/-- every constant `c i` filled with `τ i`. -/
def fillH (τ : α → Term) : GT α → Term
  | .S => .S
  | .c i => τ i
  | .app f x => .app (fillH τ f) (fillH τ x)

/-- the BEKW state with the constant `c i` read as state `σ i`. -/
def stH (σ : α → Nat) : GT α → Nat
  | .S => 0
  | .c i => σ i
  | .app f x => d (stH σ f) (stH σ x)

/-- **BEKW is compositional, heterogeneous form** [kernel]. -/
theorem st_fillH (τ : α → Term) : ∀ t : GT α, st (fillH τ t) = stH (fun i => st (τ i)) t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [fillH, stH, HnfAut.st, st_fillH τ f, st_fillH τ x]

/-- the state of a filling, read through the state map of the fillers. -/
theorem st_fillH_of {σ : α → Nat} {τ : α → Term} (h : ∀ i, st (τ i) = σ i) : ∀ t : GT α,
    st (fillH τ t) = stH σ t
  | .S => rfl
  | .c i => h i
  | .app f x => by simp only [fillH, stH, HnfAut.st, st_fillH_of h f, st_fillH_of h x]

/-- **The heterogeneous class**: the filler of `c i` is K-free, anchored and in state `σ i` (no shape). -/
def ClsH (σ : α → Nat) (τ : α → Term) : Prop := ∀ i, ClsFH0 (σ i) (τ i)

theorem ClsH.st_fill {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) (t : GT α) : st (fillH τ t) = stH σ t :=
  st_fillH_of (fun i => (c i).hst) t

theorem ClsH.lt {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) (i : α) : σ i < 35 :=
  (c i).hst ▸ HnfAut.st_lt (τ i)

theorem kfree_fillH {τ : α → Term} (hk : ∀ i, KFree (τ i)) : ∀ t : GT α, KFree (fillH τ t)
  | .S => .S
  | .c i => hk i
  | .app f x => .app (kfree_fillH hk f) (kfree_fillH hk x)

theorem fillH_step {τ : α → Term} {t u : GT α} (hs : C45.GT.Step t u) : fillH τ t ⟶ fillH τ u := by
  induction hs with
  | S_red a b c => exact Step.S_red _ _ _
  | appL _ ih => exact Step.appL ih
  | appR _ ih => exact Step.appR ih

theorem fillH_steps {τ : α → Term} {t u : GT α} (hs : C45.GT.Steps t u) : fillH τ t ⟶* fillH τ u := by
  induction hs with
  | refl => exact Steps.refl _
  | tail s _ ih => exact Steps.tail (fillH_step s) ih

-- ## 2. The heterogeneous reading

/-- `headOk` with `c i` read as an anchored leaf of state `σ i` that is not `S`. -/
def headOkH (σ : α → Nat) : GT α → Bool
  | .S => true
  | .c _ => false
  | .app .S _ => true
  | .app (.c b) u => stH σ (.app (.c b) u) == 34
  | .app (.app a b) u => stH σ (.app (.app a b) u) == 34

/-- `anchored` in the heterogeneous reading (a constant leaf counts as anchored). -/
def anchoredH (σ : α → Nat) : GT α → Bool
  | .S => true
  | .c _ => true
  | .app f x => headOkH σ f && anchoredH σ x

/-- right-spine height. -/
def rhH : GT α → Nat
  | .app _ x => rhH x + 1
  | _ => 0

/-- the right-spine node of height `j`. -/
def nodeAtH (j : Nat) : GT α → Option (GT α)
  | .app f x => if rhH x + 1 = j then some (.app f x) else nodeAtH j x
  | t => if j = 0 then some t else none

/-- the right-spine leaf is a constant. -/
def ySpineH : GT α → Bool
  | .S => false
  | .c _ => true
  | .app _ x => ySpineH x

/-- the constant at the bottom of the right spine (if any). -/
def spineC : GT α → Option α
  | .S => none
  | .c i => some i
  | .app _ x => spineC x

/-- the `node j` token: an S-ended, anchored right-spine node. -/
def tokNodeH (σ : α → Nat) (j : Nat) (v : GT α) : Option (GT α) :=
  match nodeAtH j v with
  | some n => if (!ySpineH n && anchoredH σ n) = true then some n else none
  | none => none

def tokS1H : GT α → Option (GT α)
  | .app (.app .S u) _ => some u
  | _ => none

def tokS2H : GT α → Option (GT α)
  | .app (.app .S _) c => some c
  | _ => none

def tokScH : GT α → Option (GT α)
  | .app .S c => some c
  | _ => none

def tokNfH (σ : α → Nat) : GT α → Option (GT α)
  | .app P _ => if stH σ P = 34 then some P else none
  | _ => none

def tokNaH (σ : α → Nat) : GT α → Option (GT α)
  | .app P c => if stH σ P = 34 then some c else none
  | _ => none

/-- a token in the heterogeneous reading. -/
def tokH (σ : α → Nat) : Tok → GT α → Option (GT α)
  | .node j => tokNodeH σ j
  | .s1 => tokS1H
  | .s2 => tokS2H
  | .sc => tokScH
  | .nf => tokNfH σ
  | .na => tokNaH σ

/-- a token list in the heterogeneous reading. -/
def extractH (σ : α → Nat) : List Tok → GT α → Option (GT α)
  | [], t => some t
  | k :: A, t =>
    match tokH σ k t with
    | some u => extractH σ A u
    | none => none

-- ## 3. Uniform agreement with `TwinRoute` (sanity)

theorem fillH_uniform (τ : Term) : ∀ t : Tm, fillH (fun _ => τ) t = C43P.fillG τ t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [fillH, C43P.fillG, fillH_uniform τ f, fillH_uniform τ x]

theorem stH_uniform (σ : Nat) : ∀ t : Tm, stH (fun _ => σ) t = SpineHole.stG σ t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [stH, SpineHole.stG, stH_uniform σ f, stH_uniform σ x]

theorem headOkH_uniform (σ : Nat) : ∀ t : Tm, headOkH (fun _ => σ) t = TwinRoute.headOkG σ t
  | .S => rfl
  | .c _ => rfl
  | .app .S _ => rfl
  | .app (.c b) u => by simp only [headOkH, TwinRoute.headOkG, stH_uniform]
  | .app (.app a b) u => by simp only [headOkH, TwinRoute.headOkG, stH_uniform]

theorem anchoredH_uniform (σ : Nat) : ∀ t : Tm, anchoredH (fun _ => σ) t = TwinRoute.anchoredG σ t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [anchoredH, TwinRoute.anchoredG, headOkH_uniform, anchoredH_uniform σ x]

theorem rhH_uniform : ∀ t : Tm, rhH t = TwinRoute.rhG t
  | .S => rfl
  | .c _ => rfl
  | .app _ x => by simp only [rhH, TwinRoute.rhG, rhH_uniform x]

theorem nodeAtH_uniform (j : Nat) : ∀ t : Tm, nodeAtH j t = TwinRoute.nodeAtG j t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [nodeAtH, TwinRoute.nodeAtG, rhH_uniform, nodeAtH_uniform j x]

theorem ySpineH_uniform : ∀ t : Tm, ySpineH t = TwinFinalHit.ySpine t
  | .S => rfl
  | .c _ => rfl
  | .app _ x => by simp only [ySpineH, TwinFinalHit.ySpine, ySpineH_uniform x]

/-- **uniform agreement** [kernel]: with constant maps, the heterogeneous reading on `Tm` is `TwinRoute`'s. -/
theorem tokH_uniform (σ : Nat) : ∀ (k : Tok) (t : Tm), tokH (fun _ => σ) k t = TwinRoute.tokG σ k t
  | .node j, t => by
    simp only [tokH, TwinRoute.tokG, tokNodeH, TwinRoute.tokNodeG, nodeAtH_uniform]
    cases TwinRoute.nodeAtG j t with
    | none => rfl
    | some n => simp only [ySpineH_uniform, anchoredH_uniform]
  | .s1, t => by
    simp only [tokH, TwinRoute.tokG]
    match t with
    | .app (.app .S _) _ => rfl
    | .S => rfl
    | .c _ => rfl
    | .app .S _ => rfl
    | .app (.c _) _ => rfl
    | .app (.app (.c _) _) _ => rfl
    | .app (.app (.app _ _) _) _ => rfl
  | .s2, t => by
    simp only [tokH, TwinRoute.tokG]
    match t with
    | .app (.app .S _) _ => rfl
    | .S => rfl
    | .c _ => rfl
    | .app .S _ => rfl
    | .app (.c _) _ => rfl
    | .app (.app (.c _) _) _ => rfl
    | .app (.app (.app _ _) _) _ => rfl
  | .sc, t => by
    simp only [tokH, TwinRoute.tokG]
    match t with
    | .app .S _ => rfl
    | .S => rfl
    | .c _ => rfl
    | .app (.c _) _ => rfl
    | .app (.app _ _) _ => rfl
  | .nf, t => by
    simp only [tokH, TwinRoute.tokG]
    match t with
    | .app P _ => simp only [tokNfH, TwinRoute.tokNfG, stH_uniform]
    | .S => rfl
    | .c _ => rfl
  | .na, t => by
    simp only [tokH, TwinRoute.tokG]
    match t with
    | .app P _ => simp only [tokNaH, TwinRoute.tokNaG, stH_uniform]
    | .S => rfl
    | .c _ => rfl

theorem extractH_uniform (σ : Nat) : ∀ (β : List Tok) (t : Tm),
    extractH (fun _ => σ) β t = TwinRoute.extractG σ β t
  | [], _ => rfl
  | k :: β, t => by
    simp only [extractH, TwinRoute.extractG, tokH_uniform]
    cases TwinRoute.tokG σ k t with
    | none => rfl
    | some u => exact extractH_uniform σ β u

-- ## 4. Lemma C^H

theorem rh_fillH_of_sEnded {τ : α → Term} : ∀ {v : GT α}, ySpineH v = false → rh (fillH τ v) = rhH v
  | .S, _ => rfl
  | .c _, h => by simp [ySpineH] at h
  | .app _ x, h => by
    simp only [ySpineH] at h
    simp only [fillH, rh, rhH, rh_fillH_of_sEnded (v := x) h]

/-- **the S-ended node lemma, heterogeneous** [kernel] (never looks at a filler). -/
theorem nodeAt_fillH_of_sEnded {τ : α → Term} {j : Nat} : ∀ {v n : GT α}, ySpineH v = false →
    nodeAtH j v = some n → nodeAt j (fillH τ v) = some (fillH τ n)
  | .S, n, _, h => by
    simp only [nodeAtH] at h
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h; simp [fillH, nodeAt, hj]
    · cases h
  | .c _, _, hs, _ => by simp [ySpineH] at hs
  | .app f x, n, hs, h => by
    simp only [ySpineH] at hs
    simp only [nodeAtH] at h
    simp only [fillH, nodeAt, rh_fillH_of_sEnded (τ := τ) hs]
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h; simp [hj, fillH]
    · rename_i hj; simp only [hj, if_false]; exact nodeAt_fillH_of_sEnded hs h

theorem nodeAtH_ySpine {j : Nat} : ∀ {v n : GT α}, nodeAtH j v = some n → ySpineH n = ySpineH v
  | .S, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .c _, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .app f x, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [ySpineH]; exact nodeAtH_ySpine h

theorem nodeAtH_spineC {j : Nat} : ∀ {v n : GT α}, nodeAtH j v = some n → spineC n = spineC v
  | .S, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .c _, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .app f x, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [spineC]; exact nodeAtH_spineC h

theorem headOk_fillH {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) : ∀ {f : GT α}, headOkH σ f = true →
    headOk (fillH τ f) = true
  | .S, _ => rfl
  | .c _, h => by simp [headOkH] at h
  | .app .S _, _ => rfl
  | .app (.c b) u, h => by
    have h' : stH σ (.app (.c b) u) = 34 := by
      simp only [headOkH] at h; exact beq_iff_eq.mp h
    have e : st (fillH τ (.app (.c b) u)) = 34 := by rw [c.st_fill, h']
    have hk := (c b).kf
    simp only [fillH] at e ⊢
    cases hτ : τ b with
    | S => rfl
    | K => rw [hτ] at hk; cases hk
    | app a b' => rw [hτ] at e; simp only [headOk, e]; rfl
  | .app (.app a b) u, h => by
    have h' : stH σ (.app (.app a b) u) = 34 := by
      simp only [headOkH] at h; exact beq_iff_eq.mp h
    have e : st (fillH τ (.app (.app a b) u)) = 34 := by rw [c.st_fill, h']
    simp only [fillH] at e ⊢
    simp only [headOk, e]; rfl

/-- an anchored term (heterogeneous reading) fills to an anchored term: constant leaves are filled by anchored
fillers (no S-ended hypothesis). -/
theorem anchored_fillH {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) : ∀ {n : GT α},
    anchoredH σ n = true → anchored (fillH τ n) = true
  | .S, _ => rfl
  | .c i, _ => (c i).an
  | .app f x, h => by
    simp only [anchoredH, Bool.and_eq_true] at h
    simp only [fillH, anchored, headOk_fillH c h.1, anchored_fillH c h.2, Bool.and_self]

/-- **Lemma C^H** [kernel] (R62 §3.1, heterogeneous Lemma C, soundness direction, shape-free): for every filler map
in `ClsH σ` and every `v` (any constants, any number of occurrences), a token read in the heterogeneous reading is
read on the filling, with the filled result. -/
theorem tokH_fill {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) :
    ∀ (k : Tok) {v u : GT α}, tokH σ k v = some u → SpineBottom.tok k (fillH τ v) = some (fillH τ u)
  | .node j, v, u, h => by
    simp only [tokH, tokNodeH] at h
    split at h
    · rename_i n hn
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hv : ySpineH v = false := by
          cases e : ySpineH v
          · rfl
          · exfalso
            have := nodeAtH_ySpine hn
            rw [e] at this; rw [this] at hc; exact Bool.noConfusion hc.1
        simp only [SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillH_of_sEnded hv hn,
          anchored_fillH c hc.2, if_true]
      · cases h
    · cases h
  | .s1, v, u, h => by
    match v, h with
    | .app (.app .S _) _, h =>
      simp only [tokH, tokS1H, Option.some.injEq] at h; subst h
      simp only [fillH, SpineBottom.tok, SpineBottom.tokS1]
  | .s2, v, u, h => by
    match v, h with
    | .app (.app .S _) _, h =>
      simp only [tokH, tokS2H, Option.some.injEq] at h; subst h
      simp only [fillH, SpineBottom.tok, SpineBottom.tokS2]
  | .sc, v, u, h => by
    match v, h with
    | .app .S _, h =>
      simp only [tokH, tokScH, Option.some.injEq] at h; subst h
      simp only [fillH, SpineBottom.tok, SpineBottom.tokSc]
  | .nf, v, u, h => by
    match v, h with
    | .app P _, h =>
      simp only [tokH, tokNfH] at h
      split at h
      · rename_i hP
        simp only [Option.some.injEq] at h; subst h
        have e : st (fillH τ P) = 34 := by rw [c.st_fill, hP]
        simp only [fillH, SpineBottom.tok, SpineBottom.tokNf, e, if_true]
      · cases h
  | .na, v, u, h => by
    match v, h with
    | .app P _, h =>
      simp only [tokH, tokNaH] at h
      split at h
      · rename_i hP
        simp only [Option.some.injEq] at h; subst h
        have e : st (fillH τ P) = 34 := by rw [c.st_fill, hP]
        simp only [fillH, SpineBottom.tok, SpineBottom.tokNa, e, if_true]
      · cases h

/-- **Lemma C^H, token lists** [kernel]. -/
theorem extractH_fill {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) :
    ∀ (β : List Tok) {v u : GT α}, extractH σ β v = some u → extract β (fillH τ v) = some (fillH τ u)
  | [], v, u, h => by
    simp only [extractH, Option.some.injEq] at h; subst h; rfl
  | k :: β, v, u, h => by
    simp only [extractH] at h
    split at h
    · rename_i w hw
      simp only [extract, tokH_fill c k hw]
      exact extractH_fill c β h
    · cases h

-- ## 5. Replay and the checker

/-- contract the S-redex at a path (`TwinRoute.contractAt` on `GT α`). -/
def contractAtH : List Bool → GT α → Option (GT α)
  | [], .app (.app (.app .S a) b) x => some (.app (.app a x) (.app b x))
  | false :: p, .app f x =>
    match contractAtH p f with
    | some f' => some (.app f' x)
    | none => none
  | true :: p, .app f x =>
    match contractAtH p x with
    | some x' => some (.app f x')
    | none => none
  | _, _ => none

/-- contract the redexes at the paths `ps`, in order. -/
def replayH : List (List Bool) → GT α → Option (GT α)
  | [], t => some t
  | p :: ps, t =>
    match contractAtH p t with
    | some u => replayH ps u
    | none => none

theorem contractAtH_step : ∀ (p : List Bool) {t u : GT α}, contractAtH p t = some u → C45.GT.Step t u
  | [], t, u, h => by
    match t, h with
    | .app (.app (.app .S _) _) _, h =>
      simp only [contractAtH, Option.some.injEq] at h; subst h; exact .S_red _ _ _
  | false :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAtH] at h
      split at h
      · rename_i f' hf
        simp only [Option.some.injEq] at h; subst h
        exact .appL (contractAtH_step p hf)
      · cases h
  | true :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAtH] at h
      split at h
      · rename_i x' hx
        simp only [Option.some.injEq] at h; subst h
        exact .appR (contractAtH_step p hx)
      · cases h

/-- **replay is sound** [kernel]. -/
theorem replayH_sound : ∀ (ps : List (List Bool)) {t D : GT α}, replayH ps t = some D → C45.GT.Steps t D
  | [], t, D, h => by
    simp only [replayH, Option.some.injEq] at h; subst h; exact .refl _
  | p :: ps, t, D, h => by
    simp only [replayH] at h
    split at h
    · rename_i u hu
      exact .tail (contractAtH_step p hu) (replayH_sound ps h)
    · cases h

theorem contractAtH_eq : ∀ (p : List Bool) (t : Tm), contractAtH p t = TwinRoute.contractAt p t
  | [], .app (.app (.app .S _) _) _ => rfl
  | [], .S => rfl
  | [], .c _ => rfl
  | [], .app .S _ => rfl
  | [], .app (.c _) _ => rfl
  | [], .app (.app .S _) .S => rfl
  | [], .app (.app (.c _) _) _ => rfl
  | [], .app (.app (.app (.c _) _) _) _ => rfl
  | [], .app (.app (.app (.app _ _) _) _) _ => rfl
  | false :: _, .S => rfl
  | false :: _, .c _ => rfl
  | true :: _, .S => rfl
  | true :: _, .c _ => rfl
  | false :: p, .app f x => by
    simp only [contractAtH, TwinRoute.contractAt, contractAtH_eq p f]
    cases TwinRoute.contractAt p f <;> rfl
  | true :: p, .app f x => by
    simp only [contractAtH, TwinRoute.contractAt, contractAtH_eq p x]
    cases TwinRoute.contractAt p x <;> rfl
  | [], .app (.app .S _) (.c _) => rfl
  | [], .app (.app .S _) (.app _ _) => rfl

/-- replay on `Tm` is `TwinRoute.replay`. -/
theorem replayH_eq : ∀ (ps : List (List Bool)) (t : Tm), replayH ps t = TwinRoute.replay ps t
  | [], _ => rfl
  | p :: ps, t => by
    simp only [replayH, TwinRoute.replay, contractAtH_eq]
    cases TwinRoute.contractAt p t with
    | none => rfl
    | some u => exact replayH_eq ps u

/-- **Heterogeneous final-hit exposure at the constant `j`** (R62 §3.1, Corollary C^H): a reduct `D`, a prefix `β`
and a result `E` **whose right-spine leaf is the constant `c j`**, with `β` extracting `E`'s filling from `D`'s for
every filler map in `ClsH σ`. The final hit on `fillH τ E` reads `τ j`'s right spine only (`nodeAt_fillH`). -/
def XEFH0H (σ : α → Nat) (j : α) (t : GT α) : Prop :=
  ∃ D E : GT α, ∃ β : List Tok, C45.GT.Steps t D ∧ spineC E = some j ∧
    ∀ τ, ClsH σ τ → extract β (fillH τ D) = some (fillH τ E)

/-- **the heterogeneous checker**: replay `ps` from `t` to `D`, read `β` on `D` in the heterogeneous reading, demand a
result ending in the constant `c j`. -/
def certOKH [DecidableEq α] (σ : α → Nat) (j : α) (t : GT α) (ps : List (List Bool)) (β : List Tok) : Bool :=
  match replayH ps t with
  | some D =>
    match extractH σ β D with
    | some E => decide (spineC E = some j)
    | none => false
  | none => false

/-- **Corollary C^H: `certOKH` is sound** [kernel]. -/
theorem certOKH_sound [DecidableEq α] {σ : α → Nat} {j : α} {t : GT α} {ps : List (List Bool)} {β : List Tok}
    (h : certOKH σ j t ps β = true) : XEFH0H σ j t := by
  simp only [certOKH] at h
  split at h
  · rename_i D hD
    split at h
    · rename_i E hE
      exact ⟨D, E, β, replayH_sound ps hD, of_decide_eq_true h, fun τ c => extractH_fill c β hE⟩
    · cases h
  · cases h

-- ## 6. The final hit and Lemma S^H

theorem rh_le_fillH {τ : α → Term} {j : α} : ∀ {E : GT α}, spineC E = some j → rh (τ j) ≤ rh (fillH τ E)
  | .S, h => by simp [spineC] at h
  | .c i, h => by simp only [spineC, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | .app _ x, h => by
    have := rh_le_fillH (τ := τ) (E := x) h
    simp only [fillH, rh]; exact Nat.le_succ_of_le this

/-- **the final hit reads `τ j` only** [kernel]: below `τ j`'s height, the right spine of the filling of a `c j`-ended
term is `τ j`'s. -/
theorem nodeAt_fillH {τ : α → Term} {j : α} {k : Nat} (hk : k ≤ rh (τ j)) : ∀ {E : GT α}, spineC E = some j →
    nodeAt k (fillH τ E) = nodeAt k (τ j)
  | .S, h => by simp [spineC] at h
  | .c i, h => by simp only [spineC, Option.some.injEq] at h; subst h; rfl
  | .app _ x, h => by
    have hle := rh_le_fillH (τ := τ) (E := x) h
    simp only [fillH]
    rw [SpineBottom.nodeAt_app_lt (Nat.lt_succ_of_le (Nat.le_trans hk hle))]
    exact nodeAt_fillH hk (E := x) h

theorem extract_finalH {τ : α → Term} {n : Term} {β : List Tok} {D E : GT α} {j : α} {k : Nat}
    (hk : k ≤ rh (τ j)) (hE : spineC E = some j) (hA : extract β (fillH τ D) = some (fillH τ E))
    (hn : nodeAt k (τ j) = some n) (ha : anchored n = true) :
    extract (β ++ [.node k]) (fillH τ D) = some n := by
  rw [TwinFinalHit.extract_append, hA]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillH hk hE, hn, ha, if_true]

theorem not_joinable_of_finalH_le {τ₁ τ₂ : α → Term} {j : α} (k₁ : ∀ i, KFree (τ₁ i)) (k₂ : ∀ i, KFree (τ₂ i))
    (a₁ : anchored (τ₁ j) = true) (hn₁ : NormalForm (τ₁ j)) (hn₂ : NormalForm (τ₂ j))
    (hle : rh (τ₁ j) ≤ rh (τ₂ j)) (hsuf : nodeAt (rh (τ₁ j)) (τ₂ j) ≠ some (τ₁ j))
    {t D E : GT α} {β : List Tok} (hs : C45.GT.Steps t D) (hE : spineC E = some j)
    (hA₁ : extract β (fillH τ₁ D) = some (fillH τ₁ E)) (hA₂ : extract β (fillH τ₂ D) = some (fillH τ₂ E)) :
    ¬ Joinable (fillH τ₁ t) (fillH τ₂ t) := by
  obtain ⟨n, hn⟩ := TwinFinalHit.nodeAt_exists (t := τ₂ j) hle
  have nn : NormalForm n := TwinFinalHit.nodeAt_normal hn₂ hn
  have an : anchored n = true := SpineHole.anchored_of_normal (SpineBottom.nodeAt_kfree (k₂ j) hn) nn
  have e₁ := extract_finalH (Nat.le_refl _) hE hA₁ (SpineBottom.nodeAt_self (τ₁ j)) a₁
  have e₂ := extract_finalH hle hE hA₂ hn an
  exact SpineBottom.not_joinable_of_extract (kfree_fillH k₁ t) (kfree_fillH k₂ t) (fillH_steps hs)
    (fillH_steps hs) e₁ e₂ hn₁ nn (fun e => hsuf (e ▸ hn))

/-- **Lemma S^H** [kernel] (R62 §3.4 item 1, heterogeneous Lemma S): exposure at the constant `j` separates the
fillings by two filler maps of the same class `ClsH σ` whenever their `j`-fillers are normal and rh-SUF; the fillers of
the other constants may differ arbitrarily inside their classes. -/
theorem not_joinable_of_XEFH0H {σ : α → Nat} {j : α} {τ₁ τ₂ : α → Term} (c₁ : ClsH σ τ₁) (c₂ : ClsH σ τ₂)
    (hn₁ : NormalForm (τ₁ j)) (hn₂ : NormalForm (τ₂ j)) (hsuf : RhSuf (τ₁ j) (τ₂ j)) {t : GT α}
    (hE : XEFH0H σ j t) : ¬ Joinable (fillH τ₁ t) (fillH τ₂ t) := by
  obtain ⟨D, E, β, hs, hyE, hA⟩ := hE
  have k₁ : ∀ i, KFree (τ₁ i) := fun i => (c₁ i).kf
  have k₂ : ∀ i, KFree (τ₂ i) := fun i => (c₂ i).kf
  rcases Nat.le_total (rh (τ₁ j)) (rh (τ₂ j)) with hle | hle
  · exact not_joinable_of_finalH_le k₁ k₂ (c₁ j).an hn₁ hn₂ hle hsuf.1 hs hyE (hA τ₁ c₁) (hA τ₂ c₂)
  · exact fun hj => not_joinable_of_finalH_le k₂ k₁ (c₂ j).an hn₂ hn₁ hle hsuf.2 hs hyE (hA τ₂ c₂) (hA τ₁ c₁)
      hj.symm

/-- **a heterogeneous certificate separates** [kernel]: `certOKH σ j t ps β` + both filler maps in `ClsH σ` + normal,
rh-SUF `j`-fillers. -/
theorem not_joinable_of_certOKH [DecidableEq α] {σ : α → Nat} {j : α} {τ₁ τ₂ : α → Term} (c₁ : ClsH σ τ₁)
    (c₂ : ClsH σ τ₂) (hn₁ : NormalForm (τ₁ j)) (hn₂ : NormalForm (τ₂ j)) (hsuf : RhSuf (τ₁ j) (τ₂ j)) {t : GT α}
    {ps : List (List Bool)} {β : List Tok} (h : certOKH σ j t ps β = true) :
    ¬ Joinable (fillH τ₁ t) (fillH τ₂ t) :=
  not_joinable_of_XEFH0H c₁ c₂ hn₁ hn₂ hsuf (certOKH_sound h)

/-- **twin form** [kernel]: normal K-free fillers with the same state per constant are in one class; a twin pair at
`j` (rh-SUF) and arbitrary normal K-free same-state fillers elsewhere are separated by a certificate at `j` with
`σ i = st (τ₁ i)`. -/
theorem not_joinable_of_certOKH_twin [DecidableEq α] {j : α} {τ₁ τ₂ : α → Term}
    (hk₁ : ∀ i, KFree (τ₁ i)) (hk₂ : ∀ i, KFree (τ₂ i)) (hn₁ : ∀ i, NormalForm (τ₁ i))
    (hn₂ : ∀ i, NormalForm (τ₂ i)) (hst : ∀ i, st (τ₂ i) = st (τ₁ i)) (hsuf : RhSuf (τ₁ j) (τ₂ j)) {t : GT α}
    {ps : List (List Bool)} {β : List Tok} (h : certOKH (fun i => st (τ₁ i)) j t ps β = true) :
    ¬ Joinable (fillH τ₁ t) (fillH τ₂ t) :=
  not_joinable_of_certOKH (fun i => ⟨hk₁ i, SpineHole.anchored_of_normal (hk₁ i) (hn₁ i), rfl⟩)
    (fun i => ⟨hk₂ i, SpineHole.anchored_of_normal (hk₂ i) (hn₂ i), hst i⟩) (hn₁ j) (hn₂ j) hsuf h

-- ## 7. Lemma P^H: constant-ended node tokens

theorem rh_fillH_cEnded {τ : α → Term} {i : α} : ∀ {v : GT α}, spineC v = some i →
    rh (fillH τ v) = rhH v + rh (τ i)
  | .S, h => by simp [spineC] at h
  | .c i', h => by
    simp only [spineC, Option.some.injEq] at h; subst h
    simp only [fillH, rhH, Nat.zero_add]
  | .app _ x, h => by
    simp only [spineC] at h
    simp only [fillH, rh, rhH, rh_fillH_cEnded (v := x) h, Nat.add_right_comm]

/-- **the constant-ended node lemma** [kernel] (Lemma P^H, node part): a `c i`-ended right-spine node of `v` at height
`j` is the node at height `j + rh (τ i)` of `fillH τ v`. -/
theorem nodeAt_fillH_cEnded {τ : α → Term} {i : α} {j : Nat} : ∀ {v n : GT α}, spineC v = some i →
    nodeAtH j v = some n → nodeAt (j + rh (τ i)) (fillH τ v) = some (fillH τ n)
  | .S, _, hs, _ => by simp [spineC] at hs
  | .c i', n, hs, h => by
    simp only [spineC, Option.some.injEq] at hs; subst hs
    simp only [nodeAtH] at h
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h; subst hj
      simp only [fillH, Nat.zero_add]; exact SpineBottom.nodeAt_self _
    · cases h
  | .app f x, n, hs, h => by
    simp only [spineC] at hs
    simp only [nodeAtH] at h
    have e : (rh (fillH τ x) + 1 = j + rh (τ i)) ↔ (rhH x + 1 = j) := by
      rw [rh_fillH_cEnded hs, Nat.add_right_comm]; exact Nat.add_right_cancel_iff
    simp only [fillH, nodeAt]
    split at h
    · rename_i hj; simp only [Option.some.injEq] at h; subst h
      rw [if_pos (e.mpr hj)]; rfl
    · rename_i hj; rw [if_neg (fun h' => hj (e.mp h'))]; exact nodeAt_fillH_cEnded hs h

/-- **Lemma P^H** [kernel] (R62 §3.1): a `c i`-ended anchored node at height `j` of `v` is read on the filling by the
token `node (j + rh (τ i))`, with the filled node. -/
theorem tokNode_fillH_cEnded {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) {i : α} {j : Nat} {v n : GT α}
    (hs : spineC v = some i) (hn : nodeAtH j v = some n) (ha : anchoredH σ n = true) :
    SpineBottom.tok (.node (j + rh (τ i))) (fillH τ v) = some (fillH τ n) := by
  simp only [SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillH_cEnded hs hn, anchored_fillH c ha, if_true]

/-- the extended `node j` token (R52 §2.2's reading): any anchored right-spine node, S-ended or constant-ended. -/
def tokNodePH (σ : α → Nat) (j : Nat) (v : GT α) : Option (GT α) :=
  match nodeAtH j v with
  | some n => if anchoredH σ n = true then some n else none
  | none => none

/-- the extended reading: `tokH` with `node` on any anchored node. -/
def tokPH (σ : α → Nat) : Tok → GT α → Option (GT α)
  | .node j => tokNodePH σ j
  | k => tokH σ k

def extractPH (σ : α → Nat) : List Tok → GT α → Option (GT α)
  | [], t => some t
  | k :: A, t =>
    match tokPH σ k t with
    | some u => extractPH σ A u
    | none => none

/-- the token on the filling: a `node j` on a `c i`-ended term is raised by `rh (τ i)`. -/
def liftTok (τ : α → Term) (v : GT α) : Tok → Tok
  | .node j =>
    match spineC v with
    | some i => .node (j + rh (τ i))
    | none => .node j
  | k => k

/-- **α⁺_τ**: the route on the filling (each token lifted at the current symbolic term). -/
def liftRoute (σ : α → Nat) (τ : α → Term) : List Tok → GT α → List Tok
  | [], _ => []
  | k :: A, v =>
    liftTok τ v k ::
      (match tokPH σ k v with
      | some u => liftRoute σ τ A u
      | none => [])

theorem tokPH_fill {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) :
    ∀ (k : Tok) {v u : GT α}, tokPH σ k v = some u →
      SpineBottom.tok (liftTok τ v k) (fillH τ v) = some (fillH τ u)
  | .node j, v, u, h => by
    simp only [tokPH, tokNodePH] at h
    split at h
    · rename_i n hn
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h; subst h
        simp only [liftTok]
        cases hs : spineC v with
        | some i => exact tokNode_fillH_cEnded c hs hn ha
        | none =>
          have hv : ySpineH v = false := by
            have key : ∀ w : GT α, spineC w = none → ySpineH w = false := by
              intro w; induction w with
              | S => intro _; rfl
              | c _ => intro h; simp [spineC] at h
              | app _ x _ ihx => intro h; simp only [spineC] at h; simp only [ySpineH]; exact ihx h
            exact key v hs
          simp only [SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillH_of_sEnded hv hn, anchored_fillH c ha,
            if_true]
      · cases h
    · cases h
  | .s1, _, _, h => tokH_fill c .s1 h
  | .s2, _, _, h => tokH_fill c .s2 h
  | .sc, _, _, h => tokH_fill c .sc h
  | .nf, _, _, h => tokH_fill c .nf h
  | .na, _, _, h => tokH_fill c .na h

/-- **Lemma P^H, route form** [kernel] (R62 §3.1): a route of the extended reading on `v` is read on `fillH τ v` by
the lifted route α⁺_τ, with the filled result. -/
theorem extractPH_fill {σ : α → Nat} {τ : α → Term} (c : ClsH σ τ) :
    ∀ (β : List Tok) {v u : GT α}, extractPH σ β v = some u →
      extract (liftRoute σ τ β v) (fillH τ v) = some (fillH τ u)
  | [], v, u, h => by
    simp only [extractPH, Option.some.injEq] at h; subst h; rfl
  | k :: β, v, u, h => by
    simp only [extractPH] at h
    split at h
    · rename_i w hw
      simp only [liftRoute, hw, extract, tokPH_fill c k hw]
      exact extractPH_fill c β h
    · cases h

-- ## 8. σ-persistence (R62 §3.1's open item)

section Persist

variable {σ : α → Nat}

theorem stH_lt (hσ : ∀ i, σ i < 35) : ∀ t : GT α, stH σ t < 35
  | .S => by show (0 : Nat) < 35; decide
  | .c i => hσ i
  | .app _ _ => HnfAut.d_lt _ _

/-- **`stH σ` is a reduction invariant** [kernel] (constants inert; `HnfAut.model`). -/
theorem stH_step (hσ : ∀ i, σ i < 35) {t u : GT α} (h : C45.GT.Step t u) : stH σ u = stH σ t := by
  induction h with
  | S_red a b c =>
    simp only [stH]
    exact (HnfAut.model _ _ _ (stH_lt hσ a) (stH_lt hσ b) (stH_lt hσ c)).symm
  | appL _ ih => simp only [stH, ih]
  | appR _ ih => simp only [stH, ih]

theorem stH_steps (hσ : ∀ i, σ i < 35) {t u : GT α} (h : C45.GT.Steps t u) : stH σ u = stH σ t := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, stH_step hσ s]

/-- `S a b` is never in state 34 (BEKW (C1), `hnf2`). -/
theorem stH_S2_ne (hσ : ∀ i, σ i < 35) (a b : GT α) : stH σ (.app (.app .S a) b) ≠ 34 := by
  simp only [stH]; exact HnfAut.hnf2 _ _ (stH_lt hσ a) (stH_lt hσ b)

theorem step_app_shape {t u : GT α} (h : C45.GT.Step t u) : ∃ f x, u = .app f x := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem headOkH_of_st {f x : GT α} (h : stH σ (.app f x) = 34) : headOkH σ (.app f x) = true := by
  match f, h with
  | .S, _ => rfl
  | .c _, h => simp only [headOkH, h]; rfl
  | .app _ _, h => simp only [headOkH, h]; rfl

/-- inert heads stay inert (heterogeneous reading). -/
theorem headOkH_step (hσ : ∀ i, σ i < 35) {f f' : GT α} (hh : headOkH σ f = true) (h : C45.GT.Step f f') :
    headOkH σ f' = true := by
  obtain ⟨g, y, rfl⟩ := step_app_shape h
  have key : stH σ f = 34 → headOkH σ (.app g y) = true := fun e =>
    headOkH_of_st (by rw [stH_step hσ h]; exact e)
  match f, hh, h with
  | .S, _, h => cases h
  | .c _, hh, _ => simp [headOkH] at hh
  | .app .S _, _, h =>
    cases h with
    | appL s => cases s
    | appR _ => rfl
  | .app (.c _) _, hh, _ => exact key (by simp only [headOkH] at hh; exact beq_iff_eq.mp hh)
  | .app (.app _ _) _, hh, _ => exact key (by simp only [headOkH] at hh; exact beq_iff_eq.mp hh)

/-- **anchored terms are stable, heterogeneous reading** [kernel]: one S-step of an anchored term gives an anchored
term with the same right-spine height and the same right-spine leaf. -/
theorem anchoredH_step (hσ : ∀ i, σ i < 35) {t t' : GT α} (ha : anchoredH σ t = true) (h : C45.GT.Step t t') :
    anchoredH σ t' = true ∧ rhH t' = rhH t ∧ spineC t' = spineC t := by
  induction h with
  | S_red a b x =>
    exfalso
    simp only [anchoredH, headOkH, Bool.and_eq_true, beq_iff_eq] at ha
    exact stH_S2_ne hσ a b ha.1
  | appL s _ =>
    simp only [anchoredH, Bool.and_eq_true] at ha ⊢
    exact ⟨⟨headOkH_step hσ ha.1 s, ha.2⟩, rfl, rfl⟩
  | appR _ ih =>
    simp only [anchoredH, Bool.and_eq_true] at ha ⊢
    obtain ⟨h3, h4, h5⟩ := ih ha.2
    exact ⟨⟨ha.1, h3⟩, by simp only [rhH, h4], by simp only [spineC, h5]⟩

theorem anchoredH_steps (hσ : ∀ i, σ i < 35) {t t' : GT α} (ha : anchoredH σ t = true)
    (h : C45.GT.Steps t t') : anchoredH σ t' = true ∧ rhH t' = rhH t ∧ spineC t' = spineC t := by
  induction h with
  | refl => exact ⟨ha, rfl, rfl⟩
  | tail s _ ih =>
    obtain ⟨h1, h2, h3⟩ := anchoredH_step hσ ha s
    obtain ⟨h4, h5, h6⟩ := ih h1
    exact ⟨h4, h5.trans h2, h6.trans h3⟩

theorem ySpineH_eq : ∀ t : GT α, ySpineH t = (spineC t).isSome
  | .S => rfl
  | .c _ => rfl
  | .app _ x => by simp only [ySpineH, spineC, ySpineH_eq x]

theorem nodeAtH_le : ∀ {j : Nat} {t n : GT α}, nodeAtH j t = some n → j ≤ rhH t
  | j, .app f x, n, h => by
    simp only [nodeAtH] at h
    split at h
    · simp only [rhH]; omega
    · have := nodeAtH_le h; simp only [rhH]; omega
  | j, .S, n, h => by
    simp only [nodeAtH] at h; split at h
    · simp only [rhH]; omega
    · cases h
  | j, .c _, n, h => by
    simp only [nodeAtH] at h; split at h
    · simp only [rhH]; omega
    · cases h

theorem nodeAtH_self : ∀ t : GT α, nodeAtH (rhH t) t = some t
  | .app f x => by simp [nodeAtH, rhH]
  | .S => by simp [nodeAtH, rhH]
  | .c _ => by simp [nodeAtH, rhH]

theorem nodeAtH_eq_self : ∀ {j : Nat} {t n : GT α}, nodeAtH j t = some n → j = rhH t → n = t
  | j, .app f x, n, h, hj => by
    simp only [nodeAtH] at h
    simp only [rhH] at hj
    rw [if_pos hj.symm] at h
    exact (Option.some.inj h).symm
  | j, .S, n, h, _ => by
    simp only [nodeAtH] at h; split at h
    · exact (Option.some.inj h).symm
    · cases h
  | j, .c _, n, h, _ => by
    simp only [nodeAtH] at h; split at h
    · exact (Option.some.inj h).symm
    · cases h

theorem nodeAtH_app_lt {j : Nat} {f x : GT α} (hj : j < rhH x + 1) : nodeAtH j (.app f x) = nodeAtH j x := by
  simp only [nodeAtH]
  rw [if_neg (by omega)]

/-- **Lemma B, heterogeneous reading, one step.** -/
theorem nodeAtH_step (hσ : ∀ i, σ i < 35) {j : Nat} {t t' n : GT α} (h : C45.GT.Step t t')
    (hn : nodeAtH j t = some n) (ha : anchoredH σ n = true) :
    ∃ n', nodeAtH j t' = some n' ∧ anchoredH σ n' = true ∧ C45.GT.Steps n n' := by
  by_cases hj : j = rhH t
  · have e := nodeAtH_eq_self hn hj
    subst e
    obtain ⟨h1, h2, _⟩ := anchoredH_step hσ ha h
    refine ⟨t', ?_, h1, .single h⟩
    rw [hj, ← h2]; exact nodeAtH_self t'
  · have hlt : j < rhH t := Nat.lt_of_le_of_ne (nodeAtH_le hn) hj
    induction h generalizing n with
    | S_red f g x =>
      simp only [rhH] at hlt
      rw [nodeAtH_app_lt hlt] at hn
      refine ⟨n, ?_, ha, .refl n⟩
      rw [nodeAtH_app_lt (by simp only [rhH]; omega), nodeAtH_app_lt (by omega), hn]
    | appL s _ =>
      simp only [rhH] at hlt
      rw [nodeAtH_app_lt hlt] at hn
      exact ⟨n, by rw [nodeAtH_app_lt hlt, hn], ha, .refl n⟩
    | appR s ih =>
      rename_i f x x'
      simp only [rhH] at hlt
      rw [nodeAtH_app_lt hlt] at hn
      by_cases hj' : j = rhH x
      · have e := nodeAtH_eq_self hn hj'
        subst e
        obtain ⟨h3, h4, _⟩ := anchoredH_step hσ ha s
        refine ⟨x', ?_, h3, .single s⟩
        rw [nodeAtH_app_lt (by omega), hj', ← h4]; exact nodeAtH_self x'
      · obtain ⟨n', h5, h6, h7⟩ := ih hn ha hj' (Nat.lt_of_le_of_ne (nodeAtH_le hn) hj')
        have hle := nodeAtH_le h5
        exact ⟨n', by rw [nodeAtH_app_lt (by omega), h5], h6, h7⟩

/-- **Lemma B, heterogeneous reading** [kernel]. -/
theorem nodeAtH_persist (hσ : ∀ i, σ i < 35) {j : Nat} {t t' n : GT α} (h : C45.GT.Steps t t')
    (hn : nodeAtH j t = some n) (ha : anchoredH σ n = true) :
    ∃ n', nodeAtH j t' = some n' ∧ anchoredH σ n' = true ∧ C45.GT.Steps n n' := by
  induction h generalizing n with
  | refl => exact ⟨n, hn, ha, .refl n⟩
  | tail s _ ih =>
    obtain ⟨n₁, h1, h2, h3⟩ := nodeAtH_step hσ s hn ha
    obtain ⟨n', h4, h5, h6⟩ := ih h1 h2
    exact ⟨n', h4, h5, h3.trans h6⟩

theorem step_S1H {u v : GT α} (h : C45.GT.Step (.app .S u) v) : ∃ u', v = .app .S u' ∧ C45.GT.Steps u u' := by
  cases h with
  | appL s => cases s
  | appR s => exact ⟨_, rfl, .single s⟩

theorem steps_S2H {u c v : GT α} (h : C45.GT.Steps (.app (.app .S u) c) v) :
    ∃ u' c', v = .app (.app .S u') c' ∧ C45.GT.Steps u u' ∧ C45.GT.Steps c c' := by
  generalize ht : GT.app (.app .S u) c = t at h
  induction h generalizing u c with
  | refl => exact ⟨u, c, ht.symm, .refl u, .refl c⟩
  | tail s _ ih =>
    subst ht
    cases s with
    | appL s =>
      obtain ⟨u₁, rfl, h1⟩ := step_S1H s
      obtain ⟨u', c', e, h2, h3⟩ := ih rfl
      exact ⟨u', c', e, h1.trans h2, h3⟩
    | appR s =>
      obtain ⟨u', c', e, h2, h3⟩ := ih rfl
      exact ⟨u', c', e, h2, (C45.GT.Steps.single s).trans h3⟩

theorem steps_S1H {c v : GT α} (h : C45.GT.Steps (.app .S c) v) : ∃ c', v = .app .S c' ∧ C45.GT.Steps c c' := by
  generalize ht : GT.app .S c = t at h
  induction h generalizing c with
  | refl => exact ⟨c, ht.symm, .refl c⟩
  | tail s _ ih =>
    subst ht
    obtain ⟨c₁, rfl, h1⟩ := step_S1H s
    obtain ⟨c', e, h2⟩ := ih rfl
    exact ⟨c', e, h1.trans h2⟩

/-- **Lemma N, heterogeneous reading** [kernel]: if `stH σ P = 34`, every reduct of `P c` is `P' c'` with `P ⟶* P'`,
`c ⟶* c'`, `stH σ P' = 34` (a root step would need `P = S a b`, never in state 34). -/
theorem noHnf_app_persistH (hσ : ∀ i, σ i < 35) {P c v : GT α} (hP : stH σ P = 34)
    (h : C45.GT.Steps (.app P c) v) :
    ∃ P' c', v = .app P' c' ∧ C45.GT.Steps P P' ∧ C45.GT.Steps c c' ∧ stH σ P' = 34 := by
  generalize ht : GT.app P c = t at h
  induction h generalizing P c with
  | refl => exact ⟨P, c, ht.symm, .refl P, .refl c, hP⟩
  | tail s _ ih =>
    subst ht
    cases s with
    | S_red a b x => exact absurd hP (stH_S2_ne hσ a b)
    | appL s =>
      obtain ⟨P', c', e, h2, h3, h4⟩ := ih (by rw [stH_step hσ s]; exact hP) rfl
      exact ⟨P', c', e, .tail s h2, h3, h4⟩
    | appR s =>
      obtain ⟨P', c', e, h2, h3, h4⟩ := ih hP rfl
      exact ⟨P', c', e, h2, .tail s h3, h4⟩

/-- **token persistence, heterogeneous reading** [kernel]. -/
theorem tokH_persist (hσ : ∀ i, σ i < 35) : ∀ (k : Tok) {t t' x : GT α}, C45.GT.Steps t t' →
    tokH σ k t = some x → ∃ x', tokH σ k t' = some x' ∧ C45.GT.Steps x x'
  | .node j, t, t', x, hs, h => by
    simp only [tokH, tokNodeH] at h ⊢
    split at h
    · rename_i n hn
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨n', h1, h2, h3⟩ := nodeAtH_persist hσ hs hn hc.2
        have e : ySpineH n' = ySpineH x := by
          rw [ySpineH_eq, ySpineH_eq, (anchoredH_steps hσ hc.2 h3).2.2]
        refine ⟨n', ?_, h3⟩
        simp only [h1, e, hc.1, h2, Bool.and_self, if_true]
      · cases h
    · cases h
  | .s1, t, t', x, hs, h => by
    simp only [tokH] at h ⊢
    unfold tokS1H at h; split at h
    · cases h
      obtain ⟨u', c', rfl, h1, _⟩ := steps_S2H hs
      exact ⟨u', rfl, h1⟩
    · cases h
  | .s2, t, t', x, hs, h => by
    simp only [tokH] at h ⊢
    unfold tokS2H at h; split at h
    · cases h
      obtain ⟨u', c', rfl, _, h2⟩ := steps_S2H hs
      exact ⟨c', rfl, h2⟩
    · cases h
  | .sc, t, t', x, hs, h => by
    simp only [tokH] at h ⊢
    unfold tokScH at h; split at h
    · cases h
      obtain ⟨c', rfl, h1⟩ := steps_S1H hs
      exact ⟨c', rfl, h1⟩
    · cases h
  | .nf, t, t', x, hs, h => by
    simp only [tokH] at h ⊢
    unfold tokNfH at h; split at h
    · split at h
      · rename_i hP
        cases h
        obtain ⟨P', c', rfl, h3, _, h5⟩ := noHnf_app_persistH hσ hP hs
        exact ⟨P', by simp only [tokNfH, h5, if_true], h3⟩
      · cases h
    · cases h
  | .na, t, t', x, hs, h => by
    simp only [tokH] at h ⊢
    unfold tokNaH at h; split at h
    · split at h
      · rename_i hP
        cases h
        obtain ⟨P', c', rfl, _, h4, h5⟩ := noHnf_app_persistH hσ hP hs
        exact ⟨c', by simp only [tokNaH, h5, if_true], h4⟩
      · cases h
    · cases h

/-- **σ-persistence, heterogeneous form** [kernel] (R62 §3.1's open item): if every `σ i < 35`, a route read on `D` in
the heterogeneous reading is read on every S-reduct `E` of `D` (constants inert), and the result there is an S-reduct
of the result on `D`. -/
theorem extractH_persist (hσ : ∀ i, σ i < 35) : ∀ (β : List Tok) {D E u : GT α}, C45.GT.Steps D E →
    extractH σ β D = some u → ∃ uE, extractH σ β E = some uE ∧ C45.GT.Steps u uE
  | [], D, E, u, hs, h => by
    simp only [extractH] at h ⊢; cases h; exact ⟨E, rfl, hs⟩
  | k :: β, D, E, u, hs, h => by
    simp only [extractH] at h ⊢
    split at h
    · rename_i w hw
      obtain ⟨w', hw', hs'⟩ := tokH_persist hσ k hs hw
      obtain ⟨uE, h1, h2⟩ := extractH_persist hσ β hs' h
      exact ⟨uE, by simp only [hw', h1], h2⟩
    · cases h

/-- the extended reading persists too (a `node` on any anchored node; its leaf, hence its kind, is kept). -/
theorem tokPH_persist (hσ : ∀ i, σ i < 35) : ∀ (k : Tok) {t t' x : GT α}, C45.GT.Steps t t' →
    tokPH σ k t = some x → ∃ x', tokPH σ k t' = some x' ∧ C45.GT.Steps x x'
  | .node j, t, t', x, hs, h => by
    simp only [tokPH, tokNodePH] at h ⊢
    split at h
    · rename_i n hn
      split at h
      · rename_i ha
        cases h
        obtain ⟨n', h1, h2, h3⟩ := nodeAtH_persist hσ hs hn ha
        exact ⟨n', by simp only [h1, h2, if_true], h3⟩
      · cases h
    · cases h
  | .s1, _, _, _, hs, h => tokH_persist hσ .s1 hs h
  | .s2, _, _, _, hs, h => tokH_persist hσ .s2 hs h
  | .sc, _, _, _, hs, h => tokH_persist hσ .sc hs h
  | .nf, _, _, _, hs, h => tokH_persist hσ .nf hs h
  | .na, _, _, _, hs, h => tokH_persist hσ .na hs h

theorem extractPH_persist (hσ : ∀ i, σ i < 35) : ∀ (β : List Tok) {D E u : GT α}, C45.GT.Steps D E →
    extractPH σ β D = some u → ∃ uE, extractPH σ β E = some uE ∧ C45.GT.Steps u uE
  | [], D, E, u, hs, h => by
    simp only [extractPH] at h ⊢; cases h; exact ⟨E, rfl, hs⟩
  | k :: β, D, E, u, hs, h => by
    simp only [extractPH] at h ⊢
    split at h
    · rename_i w hw
      obtain ⟨w', hw', hs'⟩ := tokPH_persist hσ k hs hw
      obtain ⟨uE, h1, h2⟩ := extractPH_persist hσ β hs' h
      exact ⟨uE, by simp only [hw', h1], h2⟩
    · cases h

/-- the right-spine leaf is an S-reduction invariant (`S a b c ⟶ a c (b c)` keeps `c`'s right spine at the bottom). -/
theorem spineC_step {t u : GT α} (h : C45.GT.Step t u) : spineC u = spineC t := by
  induction h with
  | S_red _ _ _ => rfl
  | appL _ _ => rfl
  | appR _ ih => simp only [spineC, ih]

theorem spineC_steps {t u : GT α} (h : C45.GT.Steps t u) : spineC u = spineC t := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, spineC_step s]

/-- **certificates persist** [kernel]: a route read on `D` with a `c j`-ended result is read on every S-reduct `E` of
`D` with a `c j`-ended result (σ-persistence + `spineC_steps`). With confluence (`C45.GT.Steps.confluence`) a
certificate on some reduct gives one on the normal form, when it exists (`extractH_at_nf`; R62 §3.3's "exact modulo
σ-persistence"). -/
theorem extractH_persist_final (hσ : ∀ i, σ i < 35) {β : List Tok} {D E u : GT α} {j : α}
    (hs : C45.GT.Steps D E) (h : extractH σ β D = some u) (hj : spineC u = some j) :
    ∃ uE, extractH σ β E = some uE ∧ spineC uE = some j := by
  obtain ⟨uE, h1, h2⟩ := extractH_persist hσ β hs h
  exact ⟨uE, h1, (spineC_steps h2).trans hj⟩

/-- the exposure witness of a certificate on a reduct `D` can be moved to any further reduct `E` (in particular the
normal form): the same route `β`, read on `E`, ends in the same constant. -/
theorem XEFH0H.of_reduct (hσ : ∀ i, σ i < 35) {j : α} {t D E : GT α} {β : List Tok} {u : GT α}
    (htD : C45.GT.Steps t D) (hDE : C45.GT.Steps D E) (h : extractH σ β D = some u) (hj : spineC u = some j) :
    XEFH0H σ j t := by
  obtain ⟨uE, h1, h2⟩ := extractH_persist_final hσ hDE h hj
  exact ⟨E, uE, β, htD.trans hDE, h2, fun τ c => extractH_fill c β h1⟩

/-- **a certificate on any reduct is read on the normal form** [kernel]: if `t ⟶* D` carries a `c j`-ended route
result and `t ⟶* N` with `N` irreducible, then `N` carries one too (confluence + `extractH_persist_final`). -/
theorem extractH_at_nf (hσ : ∀ i, σ i < 35) {β : List Tok} {t D N u : GT α} {j : α} (htD : C45.GT.Steps t D)
    (htN : C45.GT.Steps t N) (hN : ∀ w, C45.GT.Steps N w → w = N) (h : extractH σ β D = some u)
    (hj : spineC u = some j) : ∃ uN, extractH σ β N = some uN ∧ spineC uN = some j := by
  obtain ⟨w, hDw, hNw⟩ := C45.GT.Steps.confluence htD htN
  have e := hN w hNw
  subst e
  exact extractH_persist_final hσ hDw h hj

end Persist

/-- **σ-persistence, one-`Y` form** [kernel] (R62 §3.1): `TwinRoute`'s reading at a state `σ < 35` persists along
S-reduction. -/
theorem extractG_persist {σ : Nat} (hσ : σ < 35) (β : List Tok) {D E u : Tm} (hs : C45.GT.Steps D E)
    (h : TwinRoute.extractG σ β D = some u) :
    ∃ uE, TwinRoute.extractG σ β E = some uE ∧ C45.GT.Steps u uE := by
  rw [← extractH_uniform] at h
  obtain ⟨uE, h1, h2⟩ := extractH_persist (σ := fun _ => σ) (fun _ => hσ) β hs h
  exact ⟨uE, by rw [← extractH_uniform]; exact h1, h2⟩

-- ## 8b. The uniform specialisation: R57's Lemma P multi-hole step, and the link to `certOK` / `XEFH0`

/-- the uniform filling is the filling of the multi-hole context `toCtx w` (every constant a hole). -/
theorem fillH_toCtx (τ : Term) : ∀ w : GT α, fillH (fun _ => τ) w = fill (TwinEQ.toCtx w) τ
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [fillH, TwinEQ.toCtx, fill, fillH_toCtx τ f, fillH_toCtx τ x]

theorem liftTok_congr {τ₁ τ₂ : α → Term} (h : ∀ i, rh (τ₁ i) = rh (τ₂ i)) (v : GT α) :
    ∀ k, liftTok τ₁ v k = liftTok τ₂ v k
  | .node j => by
    simp only [liftTok]
    cases spineC v with
    | none => rfl
    | some i => simp only [h]
  | .s1 => rfl
  | .s2 => rfl
  | .sc => rfl
  | .nf => rfl
  | .na => rfl

/-- **filler maps with equal heights lift to the same route** [kernel]. -/
theorem liftRoute_congr {σ : α → Nat} {τ₁ τ₂ : α → Term} (h : ∀ i, rh (τ₁ i) = rh (τ₂ i)) :
    ∀ (β : List Tok) (v : GT α), liftRoute σ τ₁ β v = liftRoute σ τ₂ β v
  | [], _ => rfl
  | k :: β, v => by
    simp only [liftRoute, liftTok_congr h v k]
    cases tokPH σ k v with
    | none => rfl
    | some u => simp only [liftRoute_congr h β u]

/-- **Lemma P^H, uniform `Ctx` form** [kernel]: for `ClsFH0 σ τ`, a route of the extended reading on `v` is read on the
multi-hole filling `fill (toCtx v) τ` by the lifted route, with the filled result. -/
theorem extractPH_fill_ctx {σ : Nat} {τ : Term} (c : ClsFH0 σ τ) {β : List Tok} {v u : GT α}
    (h : extractPH (fun _ => σ) β v = some u) :
    extract (liftRoute (fun _ => σ) (fun _ => τ) β v) (fill (TwinEQ.toCtx v) τ) = some (fill (TwinEQ.toCtx u) τ) := by
  rw [← fillH_toCtx, ← fillH_toCtx]
  exact extractPH_fill (fun _ => c) β h

/-- **R57's Lemma P multi-hole step** [kernel] (R52 §2.2's α⁺, uniform case of P^H): let `t ⟶* D` (S-steps, every
constant an inert hole) and let a route β of the extended reading reach a bare constant `c j` of `D` at state `σ`.
For two distinct normal K-free fillers of `ClsFH0 σ` with **equal right-spine heights**, the **single** lifted route
`liftRoute … β D` reads `τ₁` on one filling of `D` and `τ₂` on the other, so the multi-hole fillings
`fill (toCtx t) τ₁`, `fill (toCtx t) τ₂` do not join. -/
theorem not_joinable_multi {σ : Nat} {τ₁ τ₂ : Term} (c₁ : ClsFH0 σ τ₁) (c₂ : ClsFH0 σ τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) (hrh : rh τ₁ = rh τ₂) {t D : GT α} {β : List Tok} {j : α}
    (hs : C45.GT.Steps t D) (h : extractPH (fun _ => σ) β D = some (.c j)) :
    ¬ Joinable (fill (TwinEQ.toCtx t) τ₁) (fill (TwinEQ.toCtx t) τ₂) := by
  have e₁ := extractPH_fill (τ := fun _ => τ₁) (fun _ => c₁) β h
  have e₂ := extractPH_fill (τ := fun _ => τ₂) (fun _ => c₂) β h
  rw [liftRoute_congr (τ₂ := fun _ => τ₂) (fun _ => hrh)] at e₁
  rw [← fillH_toCtx, ← fillH_toCtx]
  exact SpineBottom.not_joinable_of_extract (kfree_fillH (fun _ => c₁.kf) t) (kfree_fillH (fun _ => c₂.kf) t)
    (fillH_steps hs) (fillH_steps hs) e₁ e₂ hn₁ hn₂ hne

theorem ySpine_of_spineC {j : Bool} : ∀ {E : Tm}, spineC E = some j → TwinFinalHit.ySpine E = true
  | .S, h => by simp [spineC] at h
  | .c _, _ => rfl
  | .app _ x, h => by simp only [spineC] at h; exact ySpine_of_spineC (E := x) h

/-- **uniform link, certificate level** [kernel]: a uniform heterogeneous certificate on `Tm` is a `TwinRoute`
certificate. -/
theorem certOK_of_certOKH {σ : Nat} {j : Bool} {t : Tm} {ps : List (List Bool)} {β : List Tok}
    (h : certOKH (fun _ => σ) j t ps β = true) : TwinRoute.certOK σ t ps β = true := by
  simp only [certOKH, replayH_eq] at h
  simp only [TwinRoute.certOK]
  cases hD : TwinRoute.replay ps t with
  | none => rw [hD] at h; cases h
  | some D =>
    rw [hD] at h
    simp only [extractH_uniform] at h ⊢
    cases hE : TwinRoute.extractG σ β D with
    | none => rw [hE] at h; cases h
    | some E =>
      rw [hE] at h
      exact ySpine_of_spineC (of_decide_eq_true h)

/-- **uniform link, exposure level** [kernel]: uniform heterogeneous exposure on `Tm` is `XEFH0`. -/
theorem XEFH0_of_XEFH0H {σ : Nat} {j : Bool} {t : Tm} (h : XEFH0H (fun _ => σ) j t) : TwinFinalHit.XEFH0 σ t := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  refine ⟨D, E, β, hs, ySpine_of_spineC hE, fun τ c => ?_⟩
  have := hA (fun _ => τ) (fun _ => c)
  rwa [fillH_uniform, fillH_uniform] at this

-- ## 9. Non-vacuity: a two-constant certificate at a heterogeneous state map

namespace Ex

open TwinFinalHit (t13a t13b)

/-- `S c₀ (S c₁) S`: two constants, one occurrence each. -/
def t2 : GT Nat := .app (.app (.app .S (.c 0)) (.app .S (.c 1))) .S

/-- the heterogeneous state map `c₀ ↦ 23` (κ's state), `c₁ ↦ 13`. -/
def σ2 : Nat → Nat
  | 0 => 23
  | _ => 13

/-- the certificate: one head reduction (`⟶ c₀ S (S c₁ S)`), then `[na, s1]`, ending in `c₁`; `na` needs
`stH σ2 (c₀ S) = d 23 0 = 34`. -/
theorem t2_cert : certOKH σ2 1 t2 [[]] [.na, .s1] = true := by decide +kernel

/-- negative checks: at the uniform map 13 the `na` test fails; the wrong final constant is rejected. -/
example : certOKH (fun _ => 13) 1 t2 [[]] [.na, .s1] = false := by decide +kernel
example : certOKH σ2 0 t2 [[]] [.na, .s1] = false := by decide +kernel

/-- the uniform map 23 also certifies (the test reads only `c₀`'s state). -/
example : certOKH (fun _ => 23) 1 t2 [[]] [.na, .s1] = true := by decide +kernel

/-- two filler maps of the class `ClsH σ2`: `c₀ ↦ κ₁ / κ₂` (state 23), `c₁ ↦ t13a / t13b` (state 13). -/
def τA : Nat → Term
  | 0 => TwinKappa.κ₁
  | _ => t13a

def τB : Nat → Term
  | 0 => TwinKappa.κ₂
  | _ => t13b

theorem τA_normal : ∀ i, NormalForm (τA i)
  | 0 => TwinOmega.kappa_normal.1
  | _ + 1 => TwinFinalHit.t13a_normal

theorem τB_normal : ∀ i, NormalForm (τB i)
  | 0 => TwinOmega.kappa_normal.2
  | _ + 1 => TwinFinalHit.t13b_normal

theorem τA_kfree : ∀ i, KFree (τA i)
  | 0 => (kFree_iff).1 rfl
  | _ + 1 => (kFree_iff).1 rfl

theorem τB_kfree : ∀ i, KFree (τB i)
  | 0 => (kFree_iff).1 rfl
  | _ + 1 => (kFree_iff).1 rfl

theorem τA_st : ∀ i, st (τA i) = σ2 i
  | 0 => by decide
  | _ + 1 => (by decide : st t13a = 13)

theorem τB_st : ∀ i, st (τB i) = σ2 i
  | 0 => by decide
  | _ + 1 => (by decide : st t13b = 13)

theorem clsA : ClsH σ2 τA := fun i =>
  ⟨τA_kfree i, SpineHole.anchored_of_normal (τA_kfree i) (τA_normal i), τA_st i⟩

theorem clsB : ClsH σ2 τB := fun i =>
  ⟨τB_kfree i, SpineHole.anchored_of_normal (τB_kfree i) (τB_normal i), τB_st i⟩

/-- **Lemma S^H, non-vacuity** [kernel]: the two fillings of `S c₀ (S c₁) S` by different fillers at **both**
constants, in **different** states (23 at `c₀`, 13 at `c₁`), are not joinable; the final hit reads only `c₁`'s
fillers `t13a` / `t13b` (rh 2 ≠ 3, rh-SUF), whatever fills `c₀` inside state 23. -/
theorem t2_separated : ¬ Joinable (fillH τA t2) (fillH τB t2) :=
  not_joinable_of_certOKH clsA clsB (τA_normal 1) (τB_normal 1) TwinFinalHit.t13_facts.2.2.2.2 t2_cert

/-- **Lemma P^H, non-vacuity** [kernel]: on `S S c₁` (right spine ending in `c₁`), the extended `node 0` token reads
the constant `c₁` itself, and the lifted route on the filling is `node (0 + rh (τ 1))`; at `τA`, `node 2` reads
`t13a`. -/
example : extractPH σ2 [.node 0] (.app (.app .S .S) (.c 1)) = some (.c 1) := by decide

example : liftRoute σ2 τA [.node 0] (.app (.app .S .S) (.c 1)) = [.node 2] := by decide

theorem pH_example : extract [.node 2] (fillH τA (.app (.app .S .S) (.c 1))) = some t13a :=
  extractPH_fill clsA [.node 0] (by decide : extractPH σ2 [.node 0] (.app (.app .S .S) (.c 1)) = some (.c 1))

/-- `c₀ S c₁`: its top node has the head `c₀ S`, anchored only because `stH σ2 (c₀ S) = d 23 0 = 34`. -/
def vP : GT Nat := .app (.app (.c 0) .S) (.c 1)

/-- **Lemma P^H with a state-dependent head and a real shift** [kernel]: `node 1` (extended) reads `vP` itself at σ2,
lifts to `node 3` at τA (`rh t13a = 2`), and reads the filling; at the uniform map 13 the head is not inert and the
token fails. -/
theorem pH_example2 : extract [.node 3] (fillH τA vP) = some (fillH τA vP) := by
  have h := extractPH_fill clsA [.node 1] (v := vP) (u := vP) (by decide)
  rwa [show liftRoute σ2 τA [.node 1] vP = [.node 3] by decide] at h

example : extractPH (fun _ => 13) [.node 1] vP = none := by decide

/-- `c₀ S (S S S c₁)` and its reduct `c₀ S (S c₁ (S c₁))` (one step in the argument). -/
def dP : GT Nat := .app (.app (.c 0) .S) (.app (.app (.app .S .S) .S) (.c 1))
def eP : GT Nat := .app (.app (.c 0) .S) (.app (.app .S (.c 1)) (.app .S (.c 1)))

theorem dP_eP : C45.GT.Steps dP eP := replayH_sound [[true]] (by decide)

/-- **σ-persistence, non-vacuity** [kernel]: `[na]` (needing `stH σ2 (c₀ S) = 34`) reads `S S S c₁` on `dP`; by
`extractH_persist` it is read on the reduct `eP`, with a reduct of the old result (here `S c₁ (S c₁)`). -/
theorem dP_persist : ∃ uE, extractH σ2 [.na] eP = some uE ∧
    C45.GT.Steps (.app (.app (.app .S .S) .S) (.c 1)) uE :=
  extractH_persist (fun i => (clsA i).hst ▸ HnfAut.st_lt _) [.na] dP_eP (by decide)

example : extractH σ2 [.na] eP = some (.app (.app .S (.c 1)) (.app .S (.c 1))) := by decide

end Ex

end TwinRouteH
