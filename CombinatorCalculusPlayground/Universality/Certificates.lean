--! # Stage 434: mismatch certificates and their soundness
-- A mismatch certificate refutes the convertibility of two symbolic terms for EVERY admissible
-- valuation of their atoms. Atoms `var 0` (`Z`) and `var 1` (`Z'`) stand for head-divergent
-- K-free terms; a `W`-atom `var v` (`v ≥ 2`) stands for `saw2W (b − k) y Z` (`v = 2 + 2k`) or
-- `saw2W (b' − k) y Z'` (`v = 3 + 2k`), the certificate valuation `σc`. The checker `checkCert`
-- head-normalises both sides symbolically (`sKind`, a symbolic head step is a head step of every
-- instance) and applies one of six rules:
-- * `arity`: both sides head-normalise to `S` with different numbers of arguments;
-- * `hnfVsDiv`: one side is an `S`-hnf, the other has an atom at its head (every atom is head-divergent);
-- * `hnfArg i c`: both are `S`-hnfs of one arity; `c` refutes the `i`-th arguments;
-- * `peel i c`: both have atoms at the head; aligning the shorter argument list with the tail of
--   the longer, `c` refutes the `i`-th aligned arguments (block peeling under head-divergent heads);
-- * `unfoldL cs` / `unfoldR cs`: the head atom of one side is a `W`-atom; its value head-reduces to
--   the engine atom applied to one of the alternatives (`wAlts`: the successor round, and for
--   `k ≥ 1` also the zero tower `saw2W_zero`), and `cs` refutes every alternative.
-- Stage 436 adds a seventh, leaf rule:
-- * `engShift`: both sides have an ENGINE atom (`var 0`/`var 1`) at the head and the difference of
--   their argument counts is, modulo the round length `q`, a distance `d ∈ D` already proved to be
--   a shift (`ShiftAt y d`); sound only under the engine valuation (`checkCert_sound_eng`).
-- `checkCert_sound` turns a checked certificate (with `D = []`) into non-convertibility for any
-- head-divergent `Z`, `Z'`; `checkCert_sound_eng` does so for engines and any proved `D`. Layered
-- certificates (`checkLayers`) grow `D` one distance at a time (`Layer2Slots.ofLayers`). The Python
-- twin is `check_cert` of `probes/stage434_certs.py` (Stage 436: `probes/stage436_shiftat.py`).
-- Stage 437 adds template-witnessed divergence (`Universality/Templates.lean`): a side may be
-- `ediv` — it head-reduces in `n₀` symbolic steps to a spine whose `m`-argument prefix (the
-- ENGINE `eng`) is an instance of a template of a checked set (`eKind`, sound by `eKind_sound`
-- through `checkTemplates_sound`), the remaining arguments being its items. Two rules use it:
-- * `ehnfVsDiv w`: one side is an `S`-hnf, the other is `ediv` by the witness `w`;
-- * `epeel i c wl wr`: `peel` where each side is `div` (witness `none`) or `ediv` (witness `some w`).
-- The unfold rules' kind guard is per rule: `unfoldL`/`unfoldR` look only at the `W`-atom side.
-- The twin is `check_cert` of `probes/stage437_templates.py`.
-- Stage 440 adds context-tower witnesses (`Universality/TemplatesCtx.lean`): a witness is an
-- `EWitness`, either `plain` (a Stage 437 `TemplateWitness`, checked as before) or `ctx` (a
-- `TemplateWitnessC` over context templates, matched by `matchTC` and checked by `checkTemplatesC`,
-- the engine prefix required to avoid the reserved hole: `maxVar < box`). The coercion
-- `TemplateWitness → EWitness` (`.plain`) keeps the Stage 437–439 instance files unchanged. The
-- twin of the `ctx` case is `e_kind_c` of `probes/stage440_ctx.py`.
-- Stage 441 adds engine unfolding (`checkCertE`, section "Engine unfolding" below): the atoms are read
-- through a growing table of kinds (`AKind`: engine, or W-term over an engine atom), engine atoms unfold
-- by the round (`unfoldEL`/`unfoldER`, fresh atoms appended), W-atoms by `saw2W_succ`/`saw2W_zero`
-- (`wAltsE`); sound for every admissible valuation (`checkCertE_sound`, `Layer2Slots.ofCertE`). `checkCert`
-- refuses the two new constructors. The twin is `check_cert_e` of `probes/stage441_unfold.py`.
import CombinatorCalculusPlayground.Universality.Symbolic
import CombinatorCalculusPlayground.Universality.Templates
import CombinatorCalculusPlayground.Universality.TemplatesCtx

open Term

/-- A template witness of head divergence: the checked template set `Ts` with step bound `N`, the
number `n₀` of symbolic entry steps, the index `i` of the entry template and its core arity `m`. -/
structure TemplateWitness where
  Ts : List Template
  N : Nat
  n₀ : Nat
  i : Nat
  m : Nat
  deriving DecidableEq, Repr

/-- A context-template witness of head divergence (Stage 440): as `TemplateWitness`, over context
templates (`TemplatesCtx.lean`). -/
structure TemplateWitnessC where
  Ts : List TemplateC
  N : Nat
  n₀ : Nat
  i : Nat
  m : Nat
  deriving DecidableEq, Repr

/-- A witness of head divergence: a plain template witness (Stage 437) or a context-template
witness (Stage 440). -/
inductive EWitness
  | plain (w : TemplateWitness)
  | ctx (w : TemplateWitnessC)
  deriving DecidableEq, Repr

instance : Coe TemplateWitness EWitness := ⟨.plain⟩

/-- The symbolic head normal form of a term: `hnf k args` is `S` applied to `k ≤ 2` arguments,
`div h args` is the atom `var h` applied to `args`, `ediv eng args w` is the template-witnessed
divergent engine `eng` applied to `args` (only `eKind` produces it). -/
inductive SKind
  | hnf (k : Nat) (args : List STerm)
  | div (h : Nat) (args : List STerm)
  | ediv (eng : STerm) (as : List STerm) (w : EWitness)
  deriving DecidableEq, Repr

/-- Symbolic head normalisation with fuel: fuel `n` allows up to `n − 1` head steps (fuel `0` gives
`none`). An atom at the spine head gives `div`, `S` with at most two arguments gives `hnf`,
otherwise one symbolic head step. -/
def sKind : Nat → STerm → Option SKind
  | 0, _ => none
  | n + 1, t =>
    match sspine t with
    | (.var h, args) => some (.div h args)
    | (.S, args) =>
      if args.length ≤ 2 then some (.hnf args.length args)
      else match sHeadStep? t with
        | some u => sKind n u
        | none => none
    | (.app _ _, _) => none

/-- **Template-witnessed divergence**: `t` head-reduces in `w.n₀` symbolic steps to a spine
`h a₁ … a_M` with `M ≥ w.m`, `w.m` is the core arity of the entry template `w.Ts[w.i]`, the
prefix `eng = h a₁ … a_m` matches that template (no source tower holes) and the template set is
checked (`checkTemplates w.Ts w.N`; for a `ctx` witness `matchTC`/`checkTemplatesC`, and `eng`
must not name the reserved hole: `eng.maxVar < box`); the result is `ediv eng [a_{m+1}, …, a_M] w`. -/
def eKind (t : STerm) : EWitness → Option SKind
  | .plain w =>
    match w.Ts[w.i]?, sHeadStepsN w.n₀ t with
    | some T, some u =>
      -- The first two guards (`… = w.m`, `w.m ≤ …`) only canonicalise the witness; soundness does not use them.
      if (sspine T.core).2.length = w.m ∧ w.m ≤ (sspine u).2.length ∧
          (matchT T [] (sapps (sspine u).1 ((sspine u).2.take w.m))).isEmpty = false ∧
          checkTemplates w.Ts w.N = true then
        some (.ediv (sapps (sspine u).1 ((sspine u).2.take w.m)) ((sspine u).2.drop w.m) (.plain w))
      else none
    | _, _ => none
  | .ctx w =>
    match w.Ts[w.i]?, sHeadStepsN w.n₀ t with
    | some T, some u =>
      -- The first three guards only canonicalise the witness (the third mirrors the twin's `e_kind_c`:
      -- the source never names `□`); soundness does not use them.
      if (sspine T.core).2.length = w.m ∧ w.m ≤ (sspine u).2.length ∧
          (sapps (sspine u).1 ((sspine u).2.take w.m)).maxVar < box ∧
          (matchTC T [] (sapps (sspine u).1 ((sspine u).2.take w.m))).isEmpty = false ∧
          checkTemplatesC w.Ts w.N = true then
        some (.ediv (sapps (sspine u).1 ((sspine u).2.take w.m)) ((sspine u).2.drop w.m) (.ctx w))
      else none
    | _, _ => none

/-- A divergent side for `epeel`: the head and the items of a `div` kind (witness `none`, the head
is the atom) or of an `ediv` kind (witness `some w`, the head is the engine). -/
def dSide (x : STerm) : Option EWitness → Option (STerm × List STerm)
  | none =>
    match sKind 200 x with
    | some (.div h as) => some (.var h, as)
    | _ => none
  | some w =>
    match eKind x w with
    | some (.ediv eng as _) => some (eng, as)
    | _ => none

/-- A mismatch certificate (nine rules, see the file header; Stage 441 adds the two engine-unfolding
rules `unfoldEL`/`unfoldER`, checked by `checkCertE` only — `checkCert` refuses them). -/
inductive Cert
  | arity
  | hnfVsDiv
  | engShift
  | hnfArg (i : Nat) (c : Cert)
  | peel (i : Nat) (c : Cert)
  | unfoldL (cs : List Cert)
  | unfoldR (cs : List Cert)
  | ehnfVsDiv (w : EWitness)
  | epeel (i : Nat) (c : Cert) (wl wr : Option EWitness)
  | unfoldEL (c : Cert)
  | unfoldER (c : Cert)
  deriving Repr

/-- The unfolding alternatives of the `W`-atom `var v` (`v ≥ 2`, `k = (v − 2) / 2`): its engine
atom `v % 2` and the argument lists it may head-reduce to under the engine atom — the successor
round `succ` (`lsym` with `0 ↦ v % 2`, `1 ↦ v + 2`) and, for `k ≥ 1`, the zero tower
`[A₁, A₂]` (`saw2W_zero`). `none` for a non-`W` atom. -/
def wAlts (ysym : STerm) (lsym : List STerm) (v : Nat) : Option (Nat × List (List STerm)) :=
  if v < 2 then none else
    let succ := lsym.map (srename (fun n => if n = 0 then v % 2 else if n = 1 then v + 2 else n))
    let A₁ : STerm := .app (.app ysym (.app (.app .S .S) ysym)) (.var (v % 2))
    let A₂ : STerm := .app (.app ysym (.var (v % 2))) A₁
    if (v - 2) / 2 = 0 then some (v % 2, [succ]) else some (v % 2, [[A₁, A₂], succ])

mutual
/-- The certificate checker: does `c` refute the convertibility of `x` and `x'`? The fuel bounds
the number of `peel`/`unfold` steps along a branch (fuel `0` forbids them); `sKind` runs with
fuel `200`. `D` is the list of proved shift distances and `q` the round length, both used only by
the leaf rule `engShift` and threaded unchanged through the recursion. -/
def checkCert (D : List Nat) (q : Nat) (ysym : STerm) (lsym : List STerm) (fuel : Nat) (x x' : STerm) :
    Cert → Bool
  | .arity =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf k _), some (.hnf k' _) => k != k'
    | _, _ => false
  | .hnfVsDiv =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf _ _), some (.div _ _) => true
    | some (.div _ _), some (.hnf _ _) => true
    | _, _ => false
  | .engShift =>
    match sKind 200 x, sKind 200 x' with
    | some (.div h as), some (.div h' as') =>
      h < 2 && h' < 2 && D.contains ((max as.length as'.length - min as.length as'.length) % q)
    | _, _ => false
  | .hnfArg i c =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf k as), some (.hnf k' as') =>
      k == k' && decide (i < k) && checkCert D q ysym lsym fuel (as.getD i .S) (as'.getD i .S) c
    | _, _ => false
  | .peel i c =>
    match fuel, sKind 200 x, sKind 200 x' with
    | f + 1, some (.div _ as), some (.div _ as') =>
      decide (i < min as.length as'.length) &&
        checkCert D q ysym lsym f ((as.drop (as.length - min as.length as'.length)).getD i .S)
          ((as'.drop (as'.length - min as.length as'.length)).getD i .S) c
    | _, _, _ => false
  | .unfoldL cs =>
    match fuel, sKind 200 x with
    | f + 1, some (.div v as) =>
      match wAlts ysym lsym v with
      | some (e, alts) => checkAlts D q ysym lsym f true e as x' alts cs
      | none => false
    | _, _ => false
  | .unfoldR cs =>
    match fuel, sKind 200 x' with
    | f + 1, some (.div v as) =>
      match wAlts ysym lsym v with
      | some (e, alts) => checkAlts D q ysym lsym f false e as x alts cs
      | none => false
    | _, _ => false
  | .ehnfVsDiv w =>
    -- `eKind` is matched BEFORE `sKind 200`: the kernel's `casesOn` is lazy, so `sKind 200` is forced only
    -- once `eKind` has succeeded on the other side, i.e. on the hnf side, and never runs 200 steps on the
    -- divergent one; the reverse order hit `maxRecDepth` under `decide`. Do not reorder the scrutinees.
    match eKind x' w, sKind 200 x with
    | some (.ediv _ _ _), some (.hnf _ _) => true
    | _, _ =>
      match eKind x w, sKind 200 x' with
      | some (.ediv _ _ _), some (.hnf _ _) => true
      | _, _ => false
  | .epeel i c wl wr =>
    match fuel, dSide x wl, dSide x' wr with
    | f + 1, some (_, as), some (_, as') =>
      decide (i < min as.length as'.length) &&
        checkCert D q ysym lsym f ((as.drop (as.length - min as.length as'.length)).getD i .S)
          ((as'.drop (as'.length - min as.length as'.length)).getD i .S) c
    | _, _, _ => false
  -- Stage 441: engine unfolding is a rule of `checkCertE` only (`checkCert` has no atom table).
  | .unfoldEL _ => false
  | .unfoldER _ => false

/-- Every alternative `alt` is refuted by its certificate: `sapps (var e) (alt ++ args)` against
the other side `other` (on the right if `left`, else on the left); the lists have equal length. -/
def checkAlts (D : List Nat) (q : Nat) (ysym : STerm) (lsym : List STerm) (fuel : Nat) (left : Bool) (e : Nat)
    (args : List STerm) (other : STerm) : List (List STerm) → List Cert → Bool
  | [], [] => true
  | alt :: alts, c :: cs =>
    (if left then checkCert D q ysym lsym fuel (sapps (.var e) (alt ++ args)) other c
      else checkCert D q ysym lsym fuel other (sapps (.var e) (alt ++ args)) c) &&
      checkAlts D q ysym lsym fuel left e args other alts cs
  | _, _ => false
end

/-- The certificate valuation: `0 ↦ Z`, `1 ↦ Z'`, `2 + 2k ↦ saw2W (b − k) y Z`,
`3 + 2k ↦ saw2W (b' − k) y Z'`. -/
def σc (y : Term) (b b' : Nat) (Z Z' : Term) : Nat → Term
  | 0 => Z
  | 1 => Z'
  | n + 2 => if n % 2 = 0 then saw2W (b - n / 2) y Z else saw2W (b' - n / 2) y Z'

-- Smoke tests: the hold-out's `d = 1` certificate is accepted at fuel 7, rejected at fuel 1 (one
-- unfold leaves no fuel for the peel), and a wrong leaf rule is rejected. `engShift` (fuel-free)
-- accepts engine heads whose count difference mod `q` is in `D`, and rejects a residue not in `D`,
-- residue `0`, and a `W`-atom head.
section
private def holdSym : STerm := .app (.app .S (.app .S (.app .S (.app .S .S)))) .S
private def holdLsym : List STerm := [(.var 1), (.app (.app (.var 0) (.app .S (.var 0))) (.var 1)), (.app (.app (.app (.var 0) (.app .S (.var 0))) (.app (.app .S (.var 0)) (.app (.var 0) (.app .S (.var 0))))) (.var 1))]
example : checkCert [] 3 holdSym holdLsym 7 (.var 2) (.app (.app (.var 1) (.app .S (.var 1))) (.var 3))
    (.unfoldL [(.peel 0 .hnfVsDiv)]) = true := by decide
example : checkCert [] 3 holdSym holdLsym 1 (.var 2) (.app (.app (.var 1) (.app .S (.var 1))) (.var 3))
    (.unfoldL [(.peel 0 .hnfVsDiv)]) = false := by decide
example : checkCert [] 3 holdSym holdLsym 7 (.var 2) (.app (.app (.var 1) (.app .S (.var 1))) (.var 3))
    (.unfoldL [(.peel 0 .arity)]) = false := by decide
example : checkCert [1] 3 holdSym holdLsym 0 (.var 0) (.app (.app (.app (.app (.var 1) .S) .S) .S) .S)
    .engShift = true := by decide
example : checkCert [2] 3 holdSym holdLsym 0 (.var 0) (.app (.app (.app (.app (.var 1) .S) .S) .S) .S)
    .engShift = false := by decide
example : checkCert [1, 2] 3 holdSym holdLsym 0 (.var 0) (.app (.app (.app (.var 0) .S) .S) .S)
    .engShift = false := by decide
example : checkCert [1] 3 holdSym holdLsym 0 (.var 2) (.app (.var 1) .S) .engShift = false := by decide

-- Stage 437: the c-countdown engine `S S S (S S) (S S) S v₁ v₅` is template-divergent by its
-- minimised witness (`countdownTs`, `N = 17`, `n₀ = 29`, entry template 0 of arity 5); a wrong
-- `n₀`, `m`, `N` or `i` is rejected. `ehnfVsDiv` refutes it against an `S`-hnf (either side), not
-- against an atom; `epeel` aligns its items `…, v₁, v₅` with `v₀`'s items `v₁, S S` and refutes the
-- pair `(v₅, S S)` (not the pair `(v₁, v₁)`, and not without fuel).
private def cdT : STerm :=
  .app (.app (.app (.app (.app (.app (.app .S .S) .S) (.app .S .S)) (.app .S .S)) .S) (.var 1)) (.var 5)
private def cdW : TemplateWitness := ⟨countdownTs, 17, 29, 0, 5⟩
example : (eKind cdT cdW).isSome = true := by decide
example : eKind cdT ({ cdW with n₀ := 30 } : TemplateWitness) = none := by decide
example : eKind cdT ({ cdW with m := 6 } : TemplateWitness) = none := by decide
example : eKind cdT ({ cdW with N := 16 } : TemplateWitness) = none := by decide
example : eKind cdT ({ cdW with i := 3 } : TemplateWitness) = none := by decide
example : checkCert [] 3 holdSym holdLsym 0 (.app .S .S) cdT (.ehnfVsDiv cdW) = true := by decide
example : checkCert [] 3 holdSym holdLsym 0 cdT .S (.ehnfVsDiv cdW) = true := by decide
example : checkCert [] 3 holdSym holdLsym 0 (.var 0) cdT (.ehnfVsDiv cdW) = false := by decide
example : checkCert [] 3 holdSym holdLsym 1 cdT (.app (.app (.var 0) (.var 1)) (.app .S .S))
    (.epeel 1 .hnfVsDiv (some cdW) none) = true := by decide
example : checkCert [] 3 holdSym holdLsym 1 cdT (.app (.app (.var 0) (.var 1)) (.app .S .S))
    (.epeel 0 .hnfVsDiv (some cdW) none) = false := by decide
example : checkCert [] 3 holdSym holdLsym 0 cdT (.app (.app (.var 0) (.var 1)) (.app .S .S))
    (.epeel 1 .hnfVsDiv (some cdW) none) = false := by decide
end

/-! ## Symbolic head normalisation is sound -/

/-- An `hnf` kind is a head reduction of every instance to `S` under the instantiated arguments. -/
theorem sKind_hnf_sound {σ : Nat → Term} {fuel : Nat} {t : STerm} {k : Nat} {args : List STerm}
    (h : sKind fuel t = some (.hnf k args)) :
    k ≤ 2 ∧ args.length = k ∧ HeadSteps (subst σ t) (apps S (args.map (subst σ))) := by
  induction fuel generalizing t with
  | zero => simp [sKind] at h
  | succ n ih =>
    rcases hs : sspine t with ⟨_ | hd | _, as⟩
    · simp only [sKind, hs] at h
      split at h
      · simp only [Option.some.injEq, SKind.hnf.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, rfl, ?_⟩
        rw [subst_sspine σ t, hs]
        exact HeadSteps.refl _
      · split at h
        · rename_i u hu
          obtain ⟨h1, h2, h3⟩ := ih h
          exact ⟨h1, h2, HeadSteps.tail (sHeadStep?_sound hu) h3⟩
        · simp at h
    · simp [sKind, hs] at h
    · simp [sKind, hs] at h

/-- A `div` kind is a head reduction of every instance to the atom's value under the instantiated
arguments. -/
theorem sKind_div_sound {σ : Nat → Term} {fuel : Nat} {t : STerm} {h : Nat} {args : List STerm}
    (hk : sKind fuel t = some (.div h args)) :
    HeadSteps (subst σ t) (apps (σ h) (args.map (subst σ))) := by
  induction fuel generalizing t with
  | zero => simp [sKind] at hk
  | succ n ih =>
    rcases hs : sspine t with ⟨_ | hd | _, as⟩
    · simp only [sKind, hs] at hk
      split at hk
      · simp at hk
      · split at hk
        · rename_i u hu
          exact HeadSteps.tail (sHeadStep?_sound hu) (ih hk)
        · simp at hk
    · simp only [sKind, hs, Option.some.injEq, SKind.div.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [subst_sspine σ t, hs]
      exact HeadSteps.refl _
    · simp [sKind, hs] at hk

/-- The head of a K-free spine is K-free. -/
theorem KFree.apps_head {t : Term} {as : List Term} (h : KFree (apps t as)) : KFree t := by
  induction as generalizing t with
  | nil => exact h
  | cons a as ih =>
    cases ih (t := Term.app t a) h with
    | app h₁ _ => exact h₁

/-- `eKind` returns its own witness. -/
theorem eKind_witness {t : STerm} {w w' : EWitness} {eng : STerm} {as : List STerm}
    (h : eKind t w = some (.ediv eng as w')) : w' = w := by
  cases w with
  | plain w =>
    rw [eKind.eq_1] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, SKind.ediv.injEq] at h
        exact h.2.2.symm
      · simp at h
    · simp at h
  | ctx w =>
    rw [eKind.eq_2] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, SKind.ediv.injEq] at h
        exact h.2.2.symm
      · simp at h
    · simp at h

/-- The spine split of the engine: `u` is the engine `h a₁ … a_m` applied to the remaining items. -/
theorem subst_spine_take_drop (σ : Nat → Term) (u : STerm) (m : Nat) :
    subst σ u = apps (subst σ (sapps (sspine u).1 ((sspine u).2.take m)))
      (((sspine u).2.drop m).map (subst σ)) := by
  conv => lhs; rw [← sspine_sapps u]
  rw [subst_sapps, subst_sapps, ← apps_append, ← List.map_append, List.take_append_drop]

/-- **Template-witnessed divergence is sound**: an `ediv` kind is a head reduction of every K-free
instance to the instantiated engine under the instantiated items, and the engine is head-divergent
(an instance of a checked template set: `checkTemplates_sound` for a `plain` witness,
`checkTemplatesC_sound` for a `ctx` witness). -/
theorem eKind_sound {σ : Nat → Term} {t : STerm} {w : EWitness} {eng : STerm} {as : List STerm}
    (h : eKind t w = some (.ediv eng as w)) (hK : KFree (subst σ t)) :
    HeadSteps (subst σ t) (apps (subst σ eng) (as.map (subst σ))) ∧ NoHnf (subst σ eng) := by
  cases w with
  | plain w =>
    rw [eKind.eq_1] at h
    split at h
    · rename_i T u hT hu
      split at h
      · rename_i hc
        obtain ⟨-, -, hm, hck⟩ := hc
        simp only [Option.some.injEq, SKind.ediv.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        have hs := sHeadStepsN_sound (σ := σ) hu
        rw [subst_spine_take_drop σ u w.m] at hs
        refine ⟨hs, ?_⟩
        have hT' : T ∈ w.Ts := List.mem_of_getElem? hT
        have hwf : wfTemplate T = true := by
          have h' := hck
          simp only [checkTemplates, Bool.and_eq_true, List.all_eq_true] at h'
          exact (h'.2 T hT').1
        obtain ⟨⟨θ, as'⟩, hmem⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp hm)
        obtain ⟨hco, heq⟩ := match_sound (σ := σ) hmem (fun _ _ _ h => absurd h List.not_mem_nil) hwf
        exact checkTemplates_sound hck hT' ⟨bval σ θ, as'.map (subst σ), hco, heq⟩
          (KFree.apps_head (hK.of_steps hs.steps))
      · simp at h
    · simp at h
  | ctx w =>
    rw [eKind.eq_2] at h
    split at h
    · rename_i T u hT hu
      split at h
      · rename_i hc
        obtain ⟨-, -, -, hm, hck⟩ := hc
        simp only [Option.some.injEq, SKind.ediv.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        have hs := sHeadStepsN_sound (σ := σ) hu
        rw [subst_spine_take_drop σ u w.m] at hs
        refine ⟨hs, ?_⟩
        have hT' : T ∈ w.Ts := List.mem_of_getElem? hT
        have hwf : wfTemplateC T = true := by
          have h' := hck
          simp only [checkTemplatesC, Bool.and_eq_true, List.all_eq_true] at h'
          exact (h'.2 T hT').1
        obtain ⟨⟨θ, as'⟩, hmem⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp hm)
        obtain ⟨hco, heq⟩ :=
          match_soundC (σ := σ) hmem (fun _ _ _ h => absurd h List.not_mem_nil) hwf
        exact checkTemplatesC_sound hck hT' ⟨bval σ θ, as'.map (subst σ), hco, heq⟩
          (KFree.apps_head (hK.of_steps hs.steps))
      · simp at h
    · simp at h

/-- A divergent side is a head reduction of every instance to its head under its items, and the
head is head-divergent (an atom's value, or a template-witnessed engine). -/
theorem dSide_sound {σ : Nat → Term} (hσN : ∀ n, NoHnf (σ n)) (hσK : ∀ n, KFree (σ n)) {x : STerm}
    {w : Option EWitness} {e : STerm} {as : List STerm} (h : dSide x w = some (e, as)) :
    HeadSteps (subst σ x) (apps (subst σ e) (as.map (subst σ))) ∧ NoHnf (subst σ e) := by
  cases w with
  | none =>
    simp only [dSide] at h
    split at h
    · rename_i v as₀ hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨sKind_div_sound hk, hσN v⟩
    · simp at h
  | some w =>
    simp only [dSide] at h
    split at h
    · rename_i eng as₀ w' hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [eKind_witness hk] at hk
      exact eKind_sound hk (subst_kfree hσK x)
    · simp at h

/-! ## Convertibility of `S`-head normal forms -/

/-- The reducts of an `S`-hnf `S a₁ ⋯ a_k` (`k ≤ 2`) are `S a₁' ⋯ a_k'` with `aᵢ ⟶* aᵢ'`. -/
theorem Steps.apps_S_shape {as : List Term} {w : Term} (ha : as.length ≤ 2) (h : apps S as ⟶* w) :
    ∃ cs, w = apps S cs ∧ StepsList as cs := by
  match as, ha with
  | [], _ => exact ⟨[], Steps.S_shape h, StepsList.nil⟩
  | [a], _ =>
    obtain ⟨a', rfl, ha'⟩ := Steps.app_S_shape h
    exact ⟨[a'], rfl, StepsList.cons ha' StepsList.nil⟩
  | [a, b], _ =>
    obtain ⟨a', b', rfl, ha', hb'⟩ := Steps.hnf2_shape h
    exact ⟨[a', b'], rfl, StepsList.cons ha' (StepsList.cons hb' StepsList.nil)⟩
  | _ :: _ :: _ :: _, ha => simp at ha

/-- `S`-hnfs are determined by their arguments. -/
theorem apps_S_inj {cs ds : List Term} (hc : cs.length ≤ 2) (hd : ds.length ≤ 2)
    (h : apps S cs = apps S ds) : cs = ds := by
  rcases cs with _ | ⟨a, _ | ⟨a₂, _ | ⟨_, _⟩⟩⟩ <;> rcases ds with _ | ⟨d, _ | ⟨d₂, _ | ⟨_, _⟩⟩⟩ <;>
    simp_all [apps]

/-- Two argument lists reducing item-wise to one list are item-wise convertible. -/
theorem JoinList.of_stepsList {as bs cs : List Term} (h₁ : StepsList as cs) (h₂ : StepsList bs cs) :
    JoinList as bs := by
  induction h₁ generalizing bs with
  | nil => cases h₂; exact JoinList.nil
  | cons ha _ ih =>
    cases h₂ with
    | cons hb h₂' => exact JoinList.cons ⟨_, ha, hb⟩ (ih h₂')

/-- **Hnf arity is a conversion invariant**: `S`-hnfs with different numbers of arguments are not
convertible. -/
theorem not_joinable_hnf_arity {as bs : List Term} (ha : as.length ≤ 2) (hb : bs.length ≤ 2)
    (hne : as.length ≠ bs.length) : ¬ Joinable (apps S as) (apps S bs) := by
  rintro ⟨w, h₁, h₂⟩
  obtain ⟨cs, rfl, hcs⟩ := Steps.apps_S_shape ha h₁
  obtain ⟨ds, hw, hds⟩ := Steps.apps_S_shape hb h₂
  have := apps_S_inj (hcs.length_eq ▸ ha) (hds.length_eq ▸ hb) hw
  exact hne (by rw [hcs.length_eq, hds.length_eq, this])

/-- Convertible `S`-hnfs of one arity have convertible arguments. -/
theorem joinable_hnf_args {as bs : List Term} (ha : as.length ≤ 2) (hl : as.length = bs.length)
    (h : Joinable (apps S as) (apps S bs)) : JoinList as bs := by
  obtain ⟨w, h₁, h₂⟩ := h
  obtain ⟨cs, rfl, hcs⟩ := Steps.apps_S_shape ha h₁
  obtain ⟨ds, hw, hds⟩ := Steps.apps_S_shape (hl ▸ ha) h₂
  have := apps_S_inj (hcs.length_eq ▸ ha) (hds.length_eq ▸ hl ▸ ha) hw
  subst this
  exact JoinList.of_stepsList hcs hds

/-- A head-divergent term is not convertible with a K-free `S`-hnf. -/
theorem not_joinable_of_noHnf_hnf {t : Term} {as : List Term} (hK : KFree (apps S as)) (ht : NoHnf t)
    (ha : as.length ≤ 2) : ¬ Joinable t (apps S as) := by
  intro h
  have := (NoHnf.of_joinable hK ht h).self
  rw [spineLength_apps] at this
  simp only [_root_.spineLength] at this
  omega

/-! ## The certificate valuation -/

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} {b b' : Nat} {Z Z' : Term}

/-- Every atom's value is head-divergent. -/
theorem σc_noHnf (hR : Layer2Round y l q) (hZ : NoHnf Z) (hZ' : NoHnf Z') (hZk : KFree Z)
    (hZk' : KFree Z') (n : Nat) : NoHnf (σc y b b' Z Z' n) := by
  rcases n with _ | _ | n
  · exact hZ
  · exact hZ'
  · simp only [σc]
    split
    · exact saw2W_noHnf hR _ hZ hZk
    · exact saw2W_noHnf hR _ hZ' hZk'

/-- Every atom's value is K-free. -/
theorem σc_kfree (hR : Layer2Round y l q) (hZk : KFree Z) (hZk' : KFree Z') (n : Nat) :
    KFree (σc y b b' Z Z' n) := by
  rcases n with _ | _ | n
  · exact hZk
  · exact hZk'
  · simp only [σc]
    split
    · exact saw2W_kfree _ hR.kfree hZk
    · exact saw2W_kfree _ hR.kfree hZk'

end

/-! ## The rules, for any valuation of head-divergent K-free atoms -/

/-- Convertibility transfers along head reductions of both sides. -/
theorem Joinable.of_headSteps {t t' u u' : Term} (h : Joinable t t') (ht : HeadSteps t u)
    (ht' : HeadSteps t' u') : Joinable u u' :=
  ((Joinable.of_steps ht.steps).symm.trans h).trans (Joinable.of_steps ht'.steps)

/-- `getD` commutes with instantiation (`subst σ .S = S`). -/
theorem getD_map_subst (σ : Nat → Term) (as : List STerm) (i : Nat) :
    (as.map (subst σ)).getD i S = subst σ (as.getD i .S) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases as[i]? <;> rfl

/-- Block peeling with alignment: under head-divergent heads, convertible spines have convertible
arguments when the shorter argument list is aligned with the tail of the longer. -/
theorem joinable_aligned {E F : Term} (hE : NoHnf E) (hF : NoHnf F) {as bs : List Term}
    (h : Joinable (apps E as) (apps F bs)) {i : Nat} (hi : i < min as.length bs.length) :
    Joinable ((as.drop (as.length - min as.length bs.length)).getD i S)
      ((bs.drop (bs.length - min as.length bs.length)).getD i S) := by
  have h' : Joinable (apps (apps E (as.take (as.length - min as.length bs.length)))
      (as.drop (as.length - min as.length bs.length)))
      (apps (apps F (bs.take (bs.length - min as.length bs.length)))
      (bs.drop (bs.length - min as.length bs.length))) := by
    rw [← apps_append, ← apps_append, List.take_append_drop, List.take_append_drop]
    exact h
  have hj := (joinable_apps_of_noHnf (hE.apps _) (hF.apps _) (by simp only [List.length_drop]; omega) h').2
  exact hj.getD i (by simp only [List.length_drop]; omega)

/-- The alternatives' certificates: every alternative has a certificate in `cs` that checks. -/
theorem checkAlts_mem {D : List Nat} {q : Nat} {ysym : STerm} {lsym : List STerm} {fuel : Nat} {left : Bool} {e : Nat}
    {args : List STerm} {other : STerm} : ∀ {alts : List (List STerm)} {cs : List Cert},
    checkAlts D q ysym lsym fuel left e args other alts cs = true → ∀ alt ∈ alts, ∃ c ∈ cs,
      (if left then checkCert D q ysym lsym fuel (sapps (.var e) (alt ++ args)) other c
        else checkCert D q ysym lsym fuel other (sapps (.var e) (alt ++ args)) c) = true
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], h, _, _ => by simp [checkAlts] at h
  | a :: alts, c :: cs, h, alt, ha => by
    simp only [checkAlts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨c, List.mem_cons_self, h.1⟩
    · obtain ⟨c', hc', h'⟩ := checkAlts_mem h.2 alt ha
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

section
variable {D : List Nat} {q : Nat} {ysym : STerm} {lsym : List STerm} {σ : Nat → Term} {fuel : Nat}
  {x x' : STerm}

/-- The `arity` rule is sound. -/
theorem cert_arity_sound (hc : checkCert D q ysym lsym fuel x x' .arity = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  obtain ⟨hk, hl, hs⟩ := sKind_hnf_sound (σ := σ) hx
  obtain ⟨hk', hl', hs'⟩ := sKind_hnf_sound (σ := σ) hx'
  intro h
  exact not_joinable_hnf_arity (by simp only [List.length_map]; omega)
    (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
    (h.of_headSteps hs hs')

/-- The `hnfVsDiv` rule is sound. -/
theorem cert_hnfVsDiv_sound (hσN : ∀ n, NoHnf (σ n)) (hσK : ∀ n, KFree (σ n))
    (hc : checkCert D q ysym lsym fuel x x' .hnfVsDiv = true) : ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  · obtain ⟨hk, hl, hs⟩ := sKind_hnf_sound (σ := σ) hx
    have hs' := sKind_div_sound (σ := σ) hx'
    intro h
    exact not_joinable_of_noHnf_hnf ((subst_kfree hσK x).of_steps hs.steps) ((hσN v').apps _)
      (by simp only [List.length_map]; omega) (h.of_headSteps hs hs').symm
  · have hs := sKind_div_sound (σ := σ) hx
    obtain ⟨hk', hl', hs'⟩ := sKind_hnf_sound (σ := σ) hx'
    intro h
    exact not_joinable_of_noHnf_hnf ((subst_kfree hσK x').of_steps hs'.steps) ((hσN v).apps _)
      (by simp only [List.length_map]; omega) (h.of_headSteps hs hs')

/-- The `engShift` rule is sound, given the shift property of the valuation (`hE`): engine-atom
heads whose argument counts differ, modulo `q`, by a distance in `D` are never convertible. -/
theorem cert_engShift_sound
    (hE : ∀ d ∈ D, ∀ (h h' : Nat) (as as' : List Term), h < 2 → h' < 2 →
      (max as.length as'.length - min as.length as'.length) % q = d →
      ¬ Joinable (apps (σ h) as) (apps (σ h') as'))
    (hc : checkCert D q ysym lsym fuel x x' .engShift = true) : ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  obtain ⟨⟨hv, hv'⟩, hd⟩ := hc
  have hs := sKind_div_sound (σ := σ) hx
  have hs' := sKind_div_sound (σ := σ) hx'
  intro h
  exact hE _ hd v v' _ _ hv hv' (by simp only [List.length_map]) (h.of_headSteps hs hs')

/-- The `hnfArg` rule is sound, given its sub-certificate. -/
theorem cert_hnfArg_sound {i : Nat} {c : Cert}
    (ih : ∀ x x', checkCert D q ysym lsym fuel x x' c = true → ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCert D q ysym lsym fuel x x' (.hnfArg i c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  obtain ⟨⟨rfl, hi⟩, hc⟩ := hc
  obtain ⟨hk, hl, hs⟩ := sKind_hnf_sound (σ := σ) hx
  obtain ⟨-, hl', hs'⟩ := sKind_hnf_sound (σ := σ) hx'
  intro h
  have hj := joinable_hnf_args (by simp only [List.length_map]; omega)
    (by simp only [List.length_map]; omega) (h.of_headSteps hs hs')
  have := hj.getD i (by simp only [List.length_map]; omega)
  rw [getD_map_subst, getD_map_subst] at this
  exact ih _ _ hc this

/-- The `peel` rule is sound, given its sub-certificate. -/
theorem cert_peel_sound (hσN : ∀ n, NoHnf (σ n)) {f i : Nat} {c : Cert}
    (ih : ∀ x x', checkCert D q ysym lsym f x x' c = true → ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCert D q ysym lsym (f + 1) x x' (.peel i c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  obtain ⟨hi, hc⟩ := hc
  have hs := sKind_div_sound (σ := σ) hx
  have hs' := sKind_div_sound (σ := σ) hx'
  intro h
  have := joinable_aligned (hσN v) (hσN v') (h.of_headSteps hs hs') (i := i)
    (by simp only [List.length_map]; omega)
  simp only [List.length_map, ← List.map_drop, getD_map_subst] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this
  exact ih _ _ hc this

/-- The `unfoldL` rule is sound, given the unfolding property of the valuation (`hU`) and the
alternatives' certificates. -/
theorem cert_unfoldL_sound {f : Nat} {cs : List Cert}
    (hU : ∀ v e alts, wAlts ysym lsym v = some (e, alts) →
      ∃ alt ∈ alts, HeadSteps (σ v) (apps (σ e) (alt.map (subst σ))))
    (ih : ∀ c ∈ cs, ∀ x x', checkCert D q ysym lsym f x x' c = true → ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCert D q ysym lsym (f + 1) x x' (.unfoldL cs) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ | ⟨e, as, w⟩ <;>
    simp [checkCert, hx] at hc
  all_goals
    rcases hw : wAlts ysym lsym v with _ | ⟨e, alts⟩ <;> simp [hw] at hc
    obtain ⟨alt, halt, hsteps⟩ := hU v e alts hw
    obtain ⟨c, hcm, hcc⟩ := checkAlts_mem hc alt halt
    simp only [if_true] at hcc
    intro h
    refine ih c hcm _ _ hcc (h.of_headSteps ?_ (HeadSteps.refl _))
    rw [subst_sapps, List.map_append, apps_append]
    exact (sKind_div_sound hx).trans (hsteps.congApps _)

/-- The `unfoldR` rule is sound (the mirror image of `unfoldL`). -/
theorem cert_unfoldR_sound {f : Nat} {cs : List Cert}
    (hU : ∀ v e alts, wAlts ysym lsym v = some (e, alts) →
      ∃ alt ∈ alts, HeadSteps (σ v) (apps (σ e) (alt.map (subst σ))))
    (ih : ∀ c ∈ cs, ∀ x x', checkCert D q ysym lsym f x x' c = true → ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCert D q ysym lsym (f + 1) x x' (.unfoldR cs) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ | ⟨e', as', w'⟩ <;>
    simp [checkCert, hx'] at hc
  all_goals
    rcases hw : wAlts ysym lsym v' with _ | ⟨e, alts⟩ <;> simp [hw] at hc
    obtain ⟨alt, halt, hsteps⟩ := hU v' e alts hw
    obtain ⟨c, hcm, hcc⟩ := checkAlts_mem hc alt halt
    simp only [Bool.false_eq_true, if_false] at hcc
    intro h
    refine ih c hcm _ _ hcc (h.of_headSteps (HeadSteps.refl _) ?_)
    rw [subst_sapps, List.map_append, apps_append]
    exact (sKind_div_sound hx').trans (hsteps.congApps _)

/-- The `ehnfVsDiv` rule is sound: an `S`-hnf is never convertible with a template-witnessed
divergent side. -/
theorem cert_ehnfVsDiv_sound (hσK : ∀ n, KFree (σ n)) {w : EWitness}
    (hc : checkCert D q ysym lsym fuel x x' (.ehnfVsDiv w) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  simp only [checkCert] at hc
  split at hc
  · rename_i eng as w' k as₀ hx' hx
    rw [eKind_witness hx'] at hx'
    obtain ⟨hk, hl, hs⟩ := sKind_hnf_sound (σ := σ) hx
    have he := eKind_sound hx' (subst_kfree hσK x')
    intro h
    exact not_joinable_of_noHnf_hnf ((subst_kfree hσK x).of_steps hs.steps) (he.2.apps _)
      (by simp only [List.length_map]; omega) (h.of_headSteps hs he.1).symm
  · split at hc
    · rename_i eng as w' k as₀ hx hx'
      rw [eKind_witness hx] at hx
      have he := eKind_sound hx (subst_kfree hσK x)
      obtain ⟨hk, hl, hs'⟩ := sKind_hnf_sound (σ := σ) hx'
      intro h
      exact not_joinable_of_noHnf_hnf ((subst_kfree hσK x').of_steps hs'.steps) (he.2.apps _)
        (by simp only [List.length_map]; omega) (h.of_headSteps he.1 hs')
    · simp at hc

/-- The `epeel` rule is sound, given its sub-certificate: `peel` with the heads' divergence from
the valuation (`div` sides) or from the template witness (`ediv` sides). -/
theorem cert_epeel_sound (hσN : ∀ n, NoHnf (σ n)) (hσK : ∀ n, KFree (σ n)) {f i : Nat} {c : Cert}
    {wl wr : Option EWitness}
    (ih : ∀ x x', checkCert D q ysym lsym f x x' c = true → ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCert D q ysym lsym (f + 1) x x' (.epeel i c wl wr) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : dSide x wl with _ | ⟨e, as⟩ <;>
    rcases hx' : dSide x' wr with _ | ⟨e', as'⟩ <;>
    simp [checkCert, hx, hx'] at hc
  obtain ⟨hi, hc⟩ := hc
  obtain ⟨hs, hE⟩ := dSide_sound hσN hσK (σ := σ) hx
  obtain ⟨hs', hE'⟩ := dSide_sound hσN hσK (σ := σ) hx'
  intro h
  have := joinable_aligned hE hE' (h.of_headSteps hs hs') (i := i)
    (by simp only [List.length_map]; omega)
  simp only [List.length_map, ← List.map_drop, getD_map_subst] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this
  exact ih _ _ hc this

/-- **The checker is sound for any valuation** of head-divergent K-free atoms with the unfolding
property and the shift property for the distances in `D` (`hE`, vacuous for `D = []`): by strong
induction on the size of the certificate. -/
theorem checkCert_sound_gen (hσN : ∀ n, NoHnf (σ n)) (hσK : ∀ n, KFree (σ n))
    (hU : ∀ v e alts, wAlts ysym lsym v = some (e, alts) →
      ∃ alt ∈ alts, HeadSteps (σ v) (apps (σ e) (alt.map (subst σ))))
    (hE : ∀ d ∈ D, ∀ (h h' : Nat) (as as' : List Term), h < 2 → h' < 2 →
      (max as.length as'.length - min as.length as'.length) % q = d →
      ¬ Joinable (apps (σ h) as) (apps (σ h') as')) :
    ∀ (N : Nat) (c : Cert), sizeOf c < N → ∀ fuel x x', checkCert D q ysym lsym fuel x x' c = true →
      ¬ Joinable (subst σ x) (subst σ x') := by
  intro N
  induction N with
  | zero => intro c h; omega
  | succ N ih =>
    intro c hN fuel x x' hc
    cases c with
    | arity => exact cert_arity_sound hc
    | hnfVsDiv => exact cert_hnfVsDiv_sound hσN hσK hc
    | engShift => exact cert_engShift_sound hE hc
    | hnfArg i c => exact cert_hnfArg_sound (ih c (by simp at hN; omega) fuel) hc
    | peel i c =>
      cases fuel with
      | zero => simp [checkCert] at hc
      | succ f => exact cert_peel_sound hσN (ih c (by simp at hN; omega) f) hc
    | unfoldL cs =>
      cases fuel with
      | zero => simp [checkCert] at hc
      | succ f =>
        exact cert_unfoldL_sound hU
          (fun c hm => ih c (by have := List.sizeOf_lt_of_mem hm; simp at hN; omega) f) hc
    | unfoldR cs =>
      cases fuel with
      | zero => simp [checkCert] at hc
      | succ f =>
        exact cert_unfoldR_sound hU
          (fun c hm => ih c (by have := List.sizeOf_lt_of_mem hm; simp at hN; omega) f) hc
    | ehnfVsDiv w => exact cert_ehnfVsDiv_sound hσK hc
    | epeel i c wl wr =>
      cases fuel with
      | zero => simp [checkCert] at hc
      | succ f => exact cert_epeel_sound hσN hσK (ih c (by simp at hN; omega) f) hc
    | unfoldEL c => simp [checkCert] at hc
    | unfoldER c => simp [checkCert] at hc

end

/-! ## The unfolding property of the certificate valuation -/

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat}

/-- The unfolding of one `W`-atom `var v` whose value is `saw2W (B − k) y Zx` (`k = (v − 2) / 2`),
whose successor atom's value is `saw2W (B − (k + 1)) y Zx` and whose engine atom's value is
`Zx`: the value head-reduces to `Zx` under one of the alternatives — the successor round
(`saw2W_succ`, while `B − k ≥ 1`) or the zero tower (`saw2W_zero`, when `B − k = 0`, so `k ≥ 1`). -/
theorem unfold_core (hR : Layer2Round y l q) {ysym : STerm} (hy : ysym.maxVar = 0)
    (hy' : subst (fun _ => S) ysym = y) {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
    (hl : ∀ Z W, l Z W = lsym.map (subst (σ₂ Z W))) {σ : Nat → Term} {v B : Nat} {Zx : Term}
    (hv : 2 ≤ v) (hB : 1 ≤ B) (hσv : σ v = saw2W (B - (v - 2) / 2) y Zx)
    (hσv2 : σ (v + 2) = saw2W (B - ((v - 2) / 2 + 1)) y Zx) (hσe : σ (v % 2) = Zx)
    {e : Nat} {alts : List (List STerm)} (hw : wAlts ysym lsym v = some (e, alts)) :
    ∃ alt ∈ alts, HeadSteps (σ v) (apps (σ e) (alt.map (subst σ))) := by
  have hys : subst σ ysym = y := (subst_closed hy σ (fun _ => S)).trans hy'
  have hsucc : ∀ m, B - (v - 2) / 2 = m + 1 → HeadSteps (σ v) (apps (σ (v % 2))
      ((lsym.map (srename (fun n => if n = 0 then v % 2 else if n = 1 then v + 2 else n))).map
        (subst σ))) := by
    intro m hm
    have heq : (lsym.map (srename (fun n => if n = 0 then v % 2 else if n = 1 then v + 2 else n))).map
        (subst σ) = l Zx (saw2W m y Zx) := by
      rw [hl, List.map_map]
      apply List.map_congr_left
      intro t ht
      simp only [Function.comp_apply, subst_srename]
      apply subst_eq_of_agree
      intro n hn
      have := hlv t ht
      rcases n with _ | _ | n
      · simp [σ₂, hσe]
      · have hm' : B - ((v - 2) / 2 + 1) = m := by omega
        simp [σ₂, hσv2, hm']
      · omega
    rw [hσv, hm, hσe, heq]
    exact saw2W_succ hR m Zx
  have hzero : B - (v - 2) / 2 = 0 → HeadSteps (σ v) (apps (σ (v % 2))
      ([STerm.app (.app ysym (.app (.app .S .S) ysym)) (.var (v % 2)),
        .app (.app ysym (.var (v % 2))) (.app (.app ysym (.app (.app .S .S) ysym)) (.var (v % 2)))].map
        (subst σ))) := by
    intro h0
    rw [hσv, h0, hσe]
    simp only [List.map_cons, List.map_nil, subst, hys, hσe]
    exact saw2W_zero y Zx
  simp only [wAlts, show ¬ v < 2 by omega, if_false] at hw
  split at hw
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨_, List.mem_singleton_self _, hsucc (B - 1) (by omega)⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rcases hk : B - (v - 2) / 2 with _ | m
    · exact ⟨_, List.mem_cons_self, hzero hk⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hsucc m hk⟩

/-- **The unfolding property of `σc`**: every `W`-atom's value head-reduces to its engine atom's
value under one of its alternatives (`wAlts`), for tower heights `b, b' ≥ 1`. -/
theorem σc_unfold (hR : Layer2Round y l q) {ysym : STerm} (hy : ysym.maxVar = 0)
    (hy' : subst (fun _ => S) ysym = y) {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
    (hl : ∀ Z W, l Z W = lsym.map (subst (σ₂ Z W))) {b b' : Nat} {Z Z' : Term} (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (v e : Nat) (alts : List (List STerm)) (hw : wAlts ysym lsym v = some (e, alts)) :
    ∃ alt ∈ alts, HeadSteps (σc y b b' Z Z' v) (apps (σc y b b' Z Z' e) (alt.map (subst (σc y b b' Z Z')))) := by
  have hv : 2 ≤ v := by
    apply Nat.le_of_not_lt
    intro hlt
    simp [wAlts, hlt] at hw
  obtain ⟨n, rfl⟩ : ∃ n, v = n + 2 := ⟨v - 2, by omega⟩
  have hn2 : n + 2 - 2 = n := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · refine unfold_core hR hy hy' hlv hl (B := b) (Zx := Z) hv hb ?_ ?_ ?_ hw
    · simp only [σc, hn, if_true, hn2]
    · have h2 : (n + 2) % 2 = 0 := by omega
      have h3 : (n + 2) / 2 = n / 2 + 1 := by omega
      simp only [σc, h2, if_true, h3, hn2]
    · have h2 : (n + 2) % 2 = 0 := by omega
      rw [h2]; rfl
  · refine unfold_core hR hy hy' hlv hl (B := b') (Zx := Z') hv hb' ?_ ?_ ?_ hw
    · simp only [σc, hn, hn2]; simp
    · have h2 : (n + 2) % 2 = 1 := by omega
      have h3 : (n + 2) / 2 = n / 2 + 1 := by omega
      simp only [σc, h2, h3, hn2]; simp
    · have h2 : (n + 2) % 2 = 1 := by omega
      rw [h2]; rfl

end

/-! ## Soundness of the checker -/

/-- **The certificate checker is sound**: a checked certificate refutes the convertibility of the
two instances, for every admissible valuation `σc y b b' Z Z'` (tower heights `b, b' ≥ 1`,
head-divergent K-free `Z`, `Z'`), when `ysym` is a closed symbolic `y` and the round list of `y`
is the instance of `lsym` (in `var 0`, `var 1` only). The certificate is checked with no proved
distances (`D = []`, so `engShift` never fires and the round length `qc` is irrelevant). -/
theorem checkCert_sound {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
    {ysym : STerm} (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (hl : ∀ Z W, l Z W = lsym.map (subst (σ₂ Z W)))
    {qc : Nat} (fuel : Nat) (c : Cert) (x x' : STerm) (hc : checkCert [] qc ysym lsym fuel x x' c = true)
    (b b' : Nat) (Z Z' : Term) (hb : 1 ≤ b) (hb' : 1 ≤ b') (hZ : NoHnf Z) (hZk : KFree Z)
    (hZ' : NoHnf Z') (hZk' : KFree Z') :
    ¬ Joinable (subst (σc y b b' Z Z') x) (subst (σc y b b' Z Z') x') :=
  checkCert_sound_gen (σc_noHnf hR hZ hZ' hZk hZk') (σc_kfree hR hZk hZk')
    (σc_unfold hR hy hy' hlv hl hb hb') (fun _ hd => absurd hd List.not_mem_nil) _ c
    (Nat.lt_succ_self _) fuel x x' hc

/-! ## Instances by computation

A trailing argument `y` with a symbolic round `lsym` (in `var 0 = Z`, `var 1 = W`) gets its
`Layer2Round` from decidable side conditions (`Layer2Round.ofSym`) and its `Layer2Slots` from one
checked certificate: a slot pair at distance `q − 2` (`Layer2Slots.ofShiftCert`, `q ≥ 3`) or the W-base
pair directly (`Layer2Slots.ofWCert`), or from layered certificates (`Layer2Slots.ofLayers`, Stage 436,
below). The generated instances are in `Universality/Sawtooth2Y.lean`. -/

/-- The round list of a symbolic round: the instances of `lsym` at `Z`, `W`. -/
def lOf (lsym : List STerm) : Term → Term → List Term := fun Z W => lsym.map (subst (σ₂ Z W))

/-- **`Layer2Round` from a symbolic round**: `ysym` is a closed symbolic `y`, `ysym Z W`
head-reduces symbolically to `Z` under `lsym` in `ry` steps, slot `sW` is `W` and slot `sH`
head-reduces symbolically to `Z` under `gsym` in `rH` steps. -/
def Layer2Round.ofSym (y : Term) (ysym : STerm) (lsym gsym : List STerm) (ry rH q sW sH : Nat)
    (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y) (_hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
    (hk : KFree y) (hq : 2 ≤ q) (hlen : lsym.length = q)
    (hround : sHeadStepsN ry (.app (.app ysym (.var 0)) (.var 1)) = some (sapps (.var 0) lsym))
    (hsW : sW < q) (hw : lsym.getD sW .S = .var 1)
    (hsH : sH < q) (hh : sHeadStepsN rH (lsym.getD sH .S) = some (sapps (.var 0) gsym)) :
    Layer2Round y (lOf lsym) q where
  sW := sW
  sH := sH
  g := lOf gsym
  r := gsym.length
  kfree := hk
  q2 := hq
  length Z W := by simp only [lOf, List.length_map, hlen]
  round Z W := by
    have h := sHeadStepsN_sound (σ := σ₂ Z W) hround
    rw [subst_sapps] at h
    simp only [subst, (subst_closed hy (σ₂ Z W) (fun _ => S)).trans hy'] at h
    exact h
  sW_lt := hsW
  wslot Z W := by
    show (lsym.map (subst (σ₂ Z W))).getD sW S = W
    rw [getD_map_subst, hw]
    rfl
  sH_lt := hsH
  hslot Z W := by
    show HeadSteps ((lsym.map (subst (σ₂ Z W))).getD sH S) (apps Z (gsym.map (subst (σ₂ Z W))))
    rw [getD_map_subst]
    have h := sHeadStepsN_sound (σ := σ₂ Z W) hh
    rw [subst_sapps] at h
    exact h
  g_length Z W := List.length_map _

/-- The left slot term: `lsym`'s slot `s` at `Z = var 0`, `W = var 2` (`saw2W b y Z`). -/
def leftSlot (lsym : List STerm) (s : Nat) : STerm :=
  srename (fun n => if n = 1 then 2 else n) (lsym.getD s .S)

/-- The right slot term: `lsym`'s slot `t` at `Z' = var 1`, `W' = var 3` (`saw2W b' y Z'`). -/
def rightSlot (lsym : List STerm) (t : Nat) : STerm :=
  srename (fun n => if n = 0 then 1 else if n = 1 then 3 else n) (lsym.getD t .S)

/-- A slot of `lsym` has its holes among `var 0`, `var 1`. -/
theorem maxVar_getD {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (s : Nat) :
    (lsym.getD s .S).maxVar ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : lsym[s]? with
  | none => simp [STerm.maxVar]
  | some t => exact hlv t (List.mem_of_getElem? h)

/-- The left slot term instantiates under `σc` to slot `s` of the round of `Z`, `saw2W b y Z`. -/
theorem leftSlot_subst {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (y : Term)
    (b b' : Nat) (Z Z' : Term) (s : Nat) :
    subst (σc y b b' Z Z') (leftSlot lsym s) = (lOf lsym Z (saw2W b y Z)).getD s S := by
  rw [leftSlot, subst_srename]
  show _ = (lsym.map (subst (σ₂ Z (saw2W b y Z)))).getD s S
  rw [getD_map_subst]
  apply subst_eq_of_agree
  intro n hn
  have := maxVar_getD hlv s
  rcases n with _ | _ | n
  · simp [σc, σ₂]
  · simp [σc, σ₂]
  · omega

/-- The right slot term instantiates under `σc` to slot `t` of the round of `Z'`, `saw2W b' y Z'`. -/
theorem rightSlot_subst {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (y : Term)
    (b b' : Nat) (Z Z' : Term) (t : Nat) :
    subst (σc y b b' Z Z') (rightSlot lsym t) = (lOf lsym Z' (saw2W b' y Z')).getD t S := by
  rw [rightSlot, subst_srename]
  show _ = (lsym.map (subst (σ₂ Z' (saw2W b' y Z')))).getD t S
  rw [getD_map_subst]
  apply subst_eq_of_agree
  intro n hn
  have := maxVar_getD hlv t
  rcases n with _ | _ | n
  · simp [σc, σ₂]
  · simp [σc, σ₂]
  · omega

/-- **`Layer2Slots` from one shift certificate** (`q ≥ 3`): `c` refutes slot `s` against slot
`s + (q − 2)` at fuel `7`, which is the hypothesis of `Layer2Slots.ofShift`. -/
theorem Layer2Slots.ofShiftCert {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (hq : 3 ≤ q) (s : Nat) (c : Cert)
    (hc : (decide (s + (q - 2) < q) &&
      checkCert [] q ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + (q - 2))) c) = true) :
    Layer2Slots y (lOf lsym) q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine Layer2Slots.ofShift hR hq s hc.1 fun b b' Z Z' hb hb' hZ hZk hZ' hZk' => ?_
  have h := checkCert_sound hR hy hy' hlv (fun _ _ => rfl) 7 _ _ _ hc.2 b b' Z Z' hb hb' hZ hZk
    hZ' hZk'
  rwa [leftSlot_subst hlv, rightSlot_subst hlv] at h

/-- The W-base left term `Z [y (S S y) Z, y Z (y (S S y) Z)]` at `Z = var 0`: the head reduct of
`W(0, y, Z)` (`saw2W_zero`). -/
def wbaseLeft (ysym : STerm) : STerm :=
  sapps (.var 0) [.app (.app ysym (.app (.app .S .S) ysym)) (.var 0),
    .app (.app ysym (.var 0)) (.app (.app ysym (.app (.app .S .S) ysym)) (.var 0))]

/-- The W-base left term instantiates under `σc` to the right-hand side of `saw2W_zero` at `Z`. -/
theorem wbaseLeft_subst {y : Term} {ysym : STerm} (hy : ysym.maxVar = 0)
    (hy' : subst (fun _ => S) ysym = y) (b b' : Nat) (Z Z' : Term) :
    subst (σc y b b' Z Z') (wbaseLeft ysym) =
      apps Z [app (app y (app (app S S) y)) Z, app (app y Z) (app (app y (app (app S S) y)) Z)] := by
  have hc : subst (σc y b b' Z Z') ysym = y := (subst_closed hy _ _).trans hy'
  simp only [wbaseLeft, subst_sapps, List.map_cons, List.map_nil, subst, hc, σc]

/-- **`Layer2Slots` from a direct W-base certificate** (any `q`): `c` refutes `wbaseLeft ysym`, the
head reduct of `W(0, y, Z)`, against the W-atom `var 3 ↦ W(1, y, Z')` (`σc` with `b = b' = 1`). -/
theorem Layer2Slots.ofWCert {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (c : Cert)
    (hc : checkCert [] q ysym lsym 7 (wbaseLeft ysym) (.var 3) c = true) : Layer2Slots y (lOf lsym) q where
  wbase j b j' b' _ _ h := by
    have hn := checkCert_sound hR hy hy' hlv (fun _ _ => rfl) 7 _ _ _ hc 1 1 (saw2F j b y)
      (saw2F j' b' y) (Nat.le_refl 1) (Nat.le_refl 1) (saw2F_noHnf hR j b) (saw2F_kfree j b hR.kfree)
      (saw2F_noHnf hR j' b') (saw2F_kfree j' b' hR.kfree)
    rw [wbaseLeft_subst hy hy'] at hn
    exact hn ((Joinable.of_steps (saw2W_zero y _).steps).symm.trans h)

/-! ## The closed W-base pair (Stage 439)

`ofWCert` refutes `wbaseLeft ysym` against the height-generic W-atom `var 3`, whose unfolding makes
`wAlts` list both the base (`B' = 1`) and the succ (`B' ≥ 2`) alternative, although the theorem only
uses `B' = 1`. Stating the right term as the closed `W(1, y, Z') = S S c y Z'` (`wbaseRight1`) removes
the W-atom: `sKind` unfolds it symbolically and no height alternative arises
(`docs/rta97-notes.md` §32). -/

/-- The symbolic `c = S (S S) (S S)` (`saw2c`). -/
def saw2cS : STerm := .app (.app .S (.app .S .S)) (.app .S .S)

/-- The W-base right term as a closed term: `W(1, y, Z') = S S c y Z'` at `Z' = var 1` (Stage 439). No
W-atom occurs, so `sKind` unfolds it and no height alternative arises. -/
def wbaseRight1 (ysym : STerm) : STerm := .app (.app (.app (.app .S .S) saw2cS) ysym) (.var 1)

/-- The closed W-base right term instantiates under any `σc` to `W(1, y, Z')`. -/
theorem wbaseRight1_subst {y : Term} {ysym : STerm} (hy : ysym.maxVar = 0)
    (hy' : subst (fun _ => S) ysym = y) (b b' : Nat) (Z Z' : Term) :
    subst (σc y b b' Z Z') (wbaseRight1 ysym) = saw2W 1 y Z' := by
  have hc : subst (σc y b b' Z Z') ysym = y := (subst_closed hy _ _).trans hy'
  simp only [wbaseRight1, saw2cS, subst, hc, σc, saw2W, tower2, saw2c]

/-- **`Layer2Slots` from a closed W-base certificate** (any `q`, Stage 439): `c` refutes `wbaseLeft ysym`,
the head reduct of `W(0, y, Z)`, against the closed `wbaseRight1 ysym = W(1, y, Z')` — the argument of
`Layer2Slots.ofWCert` with one more substitution equation (`wbaseRight1_subst`); no W-atom, so the
certificate never meets the succ height alternative (`docs/rta97-notes.md` §32). -/
theorem Layer2Slots.ofWCertClosed {y : Term} {lsym : List STerm} {q : Nat}
    (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (c : Cert)
    (hc : checkCert [] q ysym lsym 7 (wbaseLeft ysym) (wbaseRight1 ysym) c = true) :
    Layer2Slots y (lOf lsym) q where
  wbase j b j' b' _ _ h := by
    have hn := checkCert_sound hR hy hy' hlv (fun _ _ => rfl) 7 _ _ _ hc 1 1 (saw2F j b y)
      (saw2F j' b' y) (Nat.le_refl 1) (Nat.le_refl 1) (saw2F_noHnf hR j b) (saw2F_kfree j b hR.kfree)
      (saw2F_noHnf hR j' b') (saw2F_kfree j' b' hR.kfree)
    rw [wbaseLeft_subst hy hy', wbaseRight1_subst hy hy'] at hn
    exact hn ((Joinable.of_steps (saw2W_zero y _).steps).symm.trans h)

/-! ## The `engShift` rule under the engine valuation; layered certificates (Stage 436)

Under `σc y b b' Z Z'` with ENGINES `Z = saw2F j b y`, `Z' = saw2F j' b' y` (`b, b' ≥ 1`), the engine
atoms `var 0`, `var 1` are engines of cycle index `≥ 1`, so two engine-headed spines whose argument
counts differ by `k` are refuted by `ShiftAt y (k % q)` (`shiftAt_add_q` iterated). A layered
certificate proves one distance per layer, each layer's certificate using the distances of the
earlier layers (`checkLayers`, sound by `checkLayers_sound`). -/

section
variable {y : Term} {l : Term → Term → List Term} {q d : Nat} (hR : Layer2Round y l q)
include hR

/-- `ShiftAt` is closed under adding multiples of `q`. -/
theorem shiftAt_add_mul (hd : ShiftAt y d) (m : Nat) : ShiftAt y (d + m * q) := by
  induction m with
  | zero => simpa using hd
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact shiftAt_add_q hR ih

/-- `ShiftAt y k` from `ShiftAt y (k % q)`. -/
theorem shiftAt_of_mod (hd : ShiftAt y d) {k : Nat} (hk : k % q = d) : ShiftAt y k := by
  have h := shiftAt_add_mul hR hd (k / q)
  rwa [← hk, Nat.mul_comm, Nat.mod_add_div] at h

/-- Engine-headed spines with `|as| ≤ |as'|` and `(|as'| − |as|) % q = d` are not convertible: the
peel aligns `as` with the tail of `as'`, leaving `Z ~ Z' · take (|as'| − |as|) as'`. -/
theorem not_joinable_engines_le (hd : ShiftAt y d) {j b j' b' : Nat} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    {as as' : List Term} (hle : as.length ≤ as'.length) (hk : (as'.length - as.length) % q = d) :
    ¬ Joinable (apps (saw2F j b y) as) (apps (saw2F j' b' y) as') := by
  intro h
  rw [← List.take_append_drop (as'.length - as.length) as', apps_append] at h
  have hJ := joinable_apps_of_noHnf (saw2F_noHnf hR j b) ((saw2F_noHnf hR j' b').apps _)
    (by simp only [List.length_drop]; omega) h
  exact shiftAt_of_mod hR hd hk j b j' b' _ hb hb' (by simp only [List.length_take]; omega) hJ.1

/-- **Engine-headed spines** whose argument counts differ, modulo `q`, by a shift distance `d` are not
convertible (either side may be the longer). -/
theorem not_joinable_engines (hd : ShiftAt y d) {j b j' b' : Nat} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (as as' : List Term) (hk : (max as.length as'.length - min as.length as'.length) % q = d) :
    ¬ Joinable (apps (saw2F j b y) as) (apps (saw2F j' b' y) as') := by
  rcases Nat.le_total as.length as'.length with hle | hle
  · exact not_joinable_engines_le hR hd hb hb' hle
      (by rwa [show max as.length as'.length - min as.length as'.length = as'.length - as.length by
        omega] at hk)
  · intro h
    exact not_joinable_engines_le hR hd hb' hb hle
      (by rwa [show max as.length as'.length - min as.length as'.length = as.length - as'.length by
        omega] at hk) h.symm

end

/-- Under the engine valuation, the engine atoms `var 0`, `var 1` are engines of cycle index `≥ 1`
(the W-atom tower heights `B`, `B'` are independent of the engines'). -/
theorem σc_engine {y : Term} {B B' j b j' b' : Nat} (hb : 1 ≤ b) (hb' : 1 ≤ b') (h : Nat) (hh : h < 2) :
    ∃ j₀ b₀, 1 ≤ b₀ ∧ σc y B B' (saw2F j b y) (saw2F j' b' y) h = saw2F j₀ b₀ y := by
  match h, hh with
  | 0, _ => exact ⟨j, b, hb, rfl⟩
  | 1, _ => exact ⟨j', b', hb', rfl⟩

/-- **The checker is sound under an engine valuation** `σc y B B' (saw2F j b y) (saw2F j' b' y)` with
W-atom tower heights `B, B' ≥ 1` independent of the engines' cycle indices `b, b' ≥ 1`, for any list
`D` of proved shift distances: `engShift` is discharged by `not_joinable_engines`. -/
theorem checkCert_sound_eng_gen {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (D : List Nat) (hD : ∀ d ∈ D, ShiftAt y d)
    (fuel : Nat) (c : Cert) (x x' : STerm) (hc : checkCert D q ysym lsym fuel x x' c = true)
    (B B' : Nat) (hB : 1 ≤ B) (hB' : 1 ≤ B') (j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    ¬ Joinable (subst (σc y B B' (saw2F j b y) (saw2F j' b' y)) x)
      (subst (σc y B B' (saw2F j b y) (saw2F j' b' y)) x') := by
  refine checkCert_sound_gen
    (σc_noHnf hR (saw2F_noHnf hR j b) (saw2F_noHnf hR j' b') (saw2F_kfree j b hR.kfree)
      (saw2F_kfree j' b' hR.kfree))
    (σc_kfree hR (saw2F_kfree j b hR.kfree) (saw2F_kfree j' b' hR.kfree))
    (σc_unfold hR hy hy' hlv (fun _ _ => rfl) hB hB') ?_ _ c (Nat.lt_succ_self _) fuel x x' hc
  intro d hd h h' as as' hh hh' hk
  obtain ⟨j₀, b₀, hb₀, e₀⟩ := σc_engine (y := y) (B := B) (B' := B') (j := j) (j' := j') hb hb' h hh
  obtain ⟨j₁, b₁, hb₁, e₁⟩ := σc_engine (y := y) (B := B) (B' := B') (j := j) (j' := j') hb hb' h' hh'
  rw [e₀, e₁]
  exact not_joinable_engines hR (hD d hd) hb₀ hb₁ as as' hk

/-- **The checker is sound under the engine valuation** for any list `D` of proved shift distances:
`engShift` is discharged by `not_joinable_engines` (`σc` maps `var 0`, `var 1` to the engines). -/
theorem checkCert_sound_eng {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (D : List Nat) (hD : ∀ d ∈ D, ShiftAt y d)
    (fuel : Nat) (c : Cert) (x x' : STerm) (hc : checkCert D q ysym lsym fuel x x' c = true)
    (j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    ¬ Joinable (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x)
      (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x') :=
  checkCert_sound_eng_gen hR ysym hy hy' hlv D hD fuel c x x' hc b b' hb hb' j b j' b' hb hb'

/-- Insert a distance `e` into `D` when `1 ≤ e < q` and `e ∉ D`. -/
def insD (q : Nat) (D : List Nat) (e : Nat) : List Nat :=
  if 1 ≤ e ∧ e < q ∧ e ∉ D then D ++ [e] else D

/-- Close `D` after proving the distance `d`: insert `d` and `q − d` (each only in `1 … q − 1`). -/
def closeD (q : Nat) (D : List Nat) (d : Nat) : List Nat :=
  insD q (insD q D d) (q - d)

/-- A member of `insD q D e` is in `D` or is `e` with `1 ≤ e < q`. -/
theorem mem_insD {q : Nat} {D : List Nat} {e e' : Nat} (h : e' ∈ insD q D e) :
    e' ∈ D ∨ (e' = e ∧ 1 ≤ e ∧ e < q) := by
  unfold insD at h
  split at h
  · rename_i hc
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr ⟨List.mem_singleton.mp h, hc.1, hc.2.1⟩
  · exact .inl h

/-- `closeD` preserves the invariant: with `ShiftAt y d`, every distance of `closeD q D d` is a
shift (`q − d` by `shiftAt_symm`). -/
theorem closeD_sound {y : Term} {l : Term → Term → List Term} {q d : Nat} (hR : Layer2Round y l q)
    {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) (hd : ShiftAt y d) : ∀ e ∈ closeD q D d, ShiftAt y e := by
  intro e he
  rcases mem_insD he with he | ⟨rfl, h1, h2⟩
  · rcases mem_insD he with he | ⟨rfl, -, -⟩
    · exact hD e he
    · exact hd
  · exact shiftAt_symm hR hd (by omega) (by omega)

/-- **The layered checker**: each layer `(d, s, c)` proves the distance `d` (`1 ≤ d ≤ q − 1`) by a
certificate `c` refuting slot `s` against slot `s + d`, checked with the distances `D` of the earlier
layers (closed under `q − ·`); the layers succeed when `q − 2` is proved. -/
def checkLayers (ysym : STerm) (lsym : List STerm) (q : Nat) : List Nat → List (Nat × Nat × Cert) → Bool
  | D, [] => D.contains (q - 2)
  | D, (d, s, c) :: rest =>
    (decide (1 ≤ d) && decide (d ≤ q - 1) && decide (s + d < q) &&
      checkCert D q ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + d)) c) &&
      checkLayers ysym lsym q (closeD q D d) rest

/-- **One layer is sound**: with proved distances `D`, a certificate refuting slot `s` against slot
`s + d` (`s + d < q`) proves `ShiftAt y d` (`shiftAt_of_mismatch`, `checkCert_sound_eng` at `D`). -/
theorem layer_sound {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) {d s : Nat} {c : Cert}
    (hs : s + d < q) (hc : checkCert D q ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + d)) c = true) :
    ShiftAt y d :=
  shiftAt_of_mismatch hR s d hs fun j b j' b' hb hb' => by
    have h := checkCert_sound_eng hR ysym hy hy' hlv D hD 7 c _ _ hc j b j' b' hb hb'
    rwa [leftSlot_subst hlv, rightSlot_subst hlv] at h

/-- **The layered checker is sound**: from proved distances `D`, a checked list of layers proves
`ShiftAt y (q − 2)` (induction on the layers; each layer by `layer_sound` at the current `D`, then
`closeD_sound`). The `1 ≤ d` / `d ≤ q − 1` guards in `checkLayers` are search hygiene (kept to match the Python twin), not
soundness conditions. -/
theorem checkLayers_sound {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) :
    ∀ (certs : List (Nat × Nat × Cert)) (D : List Nat), (∀ e ∈ D, ShiftAt y e) →
      checkLayers ysym lsym q D certs = true → ShiftAt y (q - 2)
  | [], D, hD, hc => by
    simp only [checkLayers] at hc
    exact hD _ (by simpa using hc)
  | (d, s, c) :: rest, D, hD, hc => by
    simp only [checkLayers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨-, -⟩, hs⟩, hcc⟩, hrest⟩ := hc
    have hd : ShiftAt y d := layer_sound hR ysym hy hy' hlv hD hs hcc
    exact checkLayers_sound hR ysym hy hy' hlv rest _ (closeD_sound hR hD hd) hrest

/-- **`Layer2Slots` from layered certificates** (`q ≥ 3`): the layers prove `ShiftAt y (q − 2)`
from no distances (`checkLayers_sound`), the hypothesis of `Layer2Slots.ofShiftAt`. -/
theorem Layer2Slots.ofLayers {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (hq : 3 ≤ q) (certs : List (Nat × Nat × Cert))
    (hc : checkLayers ysym lsym q [] certs = true) : Layer2Slots y (lOf lsym) q :=
  Layer2Slots.ofShiftAt hR hq
    (checkLayers_sound hR ysym hy hy' hlv certs [] (fun _ h => absurd h List.not_mem_nil) hc)

/-- **`Layer2Slots` from a direct W-base certificate under proved distances `D`** (any `q`): as
`Layer2Slots.ofWCert`, with `engShift` available. The valuation is the engine valuation with
W-atom heights `B = B' = 1` (`var 3 ↦ W(1, y, Z')`) and engines `Z = saw2F j b y`, `Z' = saw2F j' b' y`
of any cycle indices `b, b' ≥ 1` (`checkCert_sound_eng_gen`). -/
theorem Layer2Slots.ofWCertD {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) (c : Cert)
    (hc : checkCert D q ysym lsym 7 (wbaseLeft ysym) (.var 3) c = true) : Layer2Slots y (lOf lsym) q where
  wbase j b j' b' hb hb' h := by
    have hn := checkCert_sound_eng_gen hR ysym hy hy' hlv D hD 7 c _ _ hc 1 1 (Nat.le_refl 1)
      (Nat.le_refl 1) j b j' b' hb hb'
    rw [wbaseLeft_subst hy hy'] at hn
    exact hn ((Joinable.of_steps (saw2W_zero y _).steps).symm.trans h)

/-- **`Layer2Slots` from a closed W-base certificate under proved distances `D`** (any `q`, Stage 439):
as `Layer2Slots.ofWCertClosed`, with `engShift` available (`checkCert_sound_eng_gen` instantiated at heights
1, 1 (the closed pair has no W-atom), as `Layer2Slots.ofWCertD`). No route uses it yet; it keeps the route
family symmetric (`docs/rta97-notes.md` §32). -/
theorem Layer2Slots.ofWCertClosedD {y : Term} {lsym : List STerm} {q : Nat}
    (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) (c : Cert)
    (hc : checkCert D q ysym lsym 7 (wbaseLeft ysym) (wbaseRight1 ysym) c = true) :
    Layer2Slots y (lOf lsym) q where
  wbase j b j' b' hb hb' h := by
    have hn := checkCert_sound_eng_gen hR ysym hy hy' hlv D hD 7 c _ _ hc 1 1 (Nat.le_refl 1)
      (Nat.le_refl 1) j b j' b' hb hb'
    rw [wbaseLeft_subst hy hy', wbaseRight1_subst hy hy'] at hn
    exact hn ((Joinable.of_steps (saw2W_zero y _).steps).symm.trans h)

/-- **The layered W-base checker**: the layers `(d, s, c')` as in `checkLayers` (each grows `D` by
`closeD`), then the direct W-base pair `(wbaseLeft ysym, var 3)` refuted by `c` under the final `D`. -/
def checkLayersW (ysym : STerm) (lsym : List STerm) (q : Nat) :
    List Nat → List (Nat × Nat × Cert) → Cert → Bool
  | D, [], c => checkCert D q ysym lsym 7 (wbaseLeft ysym) (.var 3) c
  | D, (d, s, c') :: rest, c =>
    (decide (1 ≤ d) && decide (d ≤ q - 1) && decide (s + d < q) &&
      checkCert D q ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + d)) c') &&
      checkLayersW ysym lsym q (closeD q D d) rest c

/-- **The layered W-base checker is sound**: from proved distances `D`, the layers prove their
distances (`layer_sound`, `closeD_sound`) and the final certificate gives `Layer2Slots`
(`Layer2Slots.ofWCertD` under the final `D`). The `1 ≤ d` / `d ≤ q − 1` guards are search hygiene (kept to match
the Python twin), not soundness conditions. -/
theorem checkLayersW_sound {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (c : Cert) :
    ∀ (certs : List (Nat × Nat × Cert)) (D : List Nat), (∀ e ∈ D, ShiftAt y e) →
      checkLayersW ysym lsym q D certs c = true → Layer2Slots y (lOf lsym) q
  | [], D, hD, hc => by
    simp only [checkLayersW] at hc
    exact Layer2Slots.ofWCertD hR ysym hy hy' hlv hD c hc
  | (d, s, c') :: rest, D, hD, hc => by
    simp only [checkLayersW, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨-, -⟩, hs⟩, hcc⟩, hrest⟩ := hc
    have hd : ShiftAt y d := layer_sound hR ysym hy hy' hlv hD hs hcc
    exact checkLayersW_sound hR ysym hy hy' hlv c rest _ (closeD_sound hR hD hd) hrest

/-- **`Layer2Slots` from layered W-base certificates** (any `q`, in particular `q = 2`, whose only
distance is `1`): `checkLayersW` from no distances (`checkLayersW_sound`). -/
theorem Layer2Slots.ofWLayers {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (certs : List (Nat × Nat × Cert)) (c : Cert)
    (hc : checkLayersW ysym lsym q [] certs c = true) : Layer2Slots y (lOf lsym) q :=
  checkLayersW_sound hR ysym hy hy' hlv c certs [] (fun _ h => absurd h List.not_mem_nil) hc

-- Smoke tests (the hold-out round `holdSym`/`holdLsym` above): its `d = 1` shift certificate (slot 0
-- against slot 1) as a one-layer certificate proves `q − 2 = 1`; no layers, or a layer at distance
-- `0`, prove nothing; `closeD` adds `d` and `q − d` once each.
section
example : checkLayers holdSym holdLsym 3 [] [(1, 0, .unfoldL [(.peel 0 .hnfVsDiv)])] = true := by decide
example : checkLayers holdSym holdLsym 3 [] [] = false := by decide
example : checkLayers holdSym holdLsym 3 [] [(0, 0, .unfoldL [(.peel 0 .hnfVsDiv)])] = false := by decide
example : closeD 5 [] 2 = [2, 3] := by decide
example : closeD 5 [3] 2 = [3, 2] := by decide
example : closeD 4 [] 2 = [2] := by decide
end

-- Smoke tests (Task 3b, the `q = 2` round of `S S (S S S (S (S S)) S)`, `yL03` of
-- `Universality/Sawtooth2Layers.lean`): its `d = 1` layer gives `D = [1]`, under which the direct W-base
-- certificate (an `engShift` leaf) is accepted; without the layer (`D = []`), or with the layer at
-- distance `0` or `2 = q`, it is rejected.
section
private def q2Sym : STerm := .app (.app .S .S) (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S .S))) .S)
private def q2Lsym : List STerm := [(.var 1), (.app (.app (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S .S))) .S) (.var 0)) (.var 1))]
private def q2Layer : Cert := .unfoldL [(.peel 0 (.unfoldL [(.peel 1 (.peel 0 .hnfVsDiv)), (.peel 1 (.peel 0 .hnfVsDiv))]))]
private def q2Cert : Cert := .unfoldR [(.peel 1 (.peel 0 (.peel 1 (.peel 1 .engShift))))]
example : checkLayersW q2Sym q2Lsym 2 [] [(1, 0, q2Layer)] q2Cert = true := by decide
example : checkLayersW q2Sym q2Lsym 2 [] [] q2Cert = false := by decide
example : checkLayersW q2Sym q2Lsym 2 [] [(0, 0, q2Layer)] q2Cert = false := by decide
example : checkLayersW q2Sym q2Lsym 2 [] [(2, 0, q2Layer)] q2Cert = false := by decide
-- mutant: the final engShift leaf replaced by hnfVsDiv must be rejected
private def q2CertBad : Cert := .unfoldR [(.peel 1 (.peel 0 (.peel 1 (.peel 1 .hnfVsDiv))))]
example : checkLayersW q2Sym q2Lsym 2 [] [(1, 0, q2Layer)] q2CertBad = false := by decide
end

/-! ## Engine unfolding: the checker over an extensible admissible valuation (Stage 441)

`checkCert` treats the engine atoms as opaque head-divergent atoms. `checkCertE` reads its atoms
through a TABLE of kinds that grows as atoms unfold: an `.eng` atom is an engine `saw2F j b y`
(`b ≥ 1`), a `.w e pos` atom is a W-term `saw2W m y Z_e` over the engine atom `e` (`m ≥ 1` when
`pos`). An engine atom unfolds by the round (`saw2F_round_any`: a fresh engine atom and a fresh
`.w _ true` atom, appended at `tab.length`, `tab.length + 1`); a W-atom unfolds by `saw2W_succ`
(a fresh `.w e false` atom at `tab.length`) or, when `pos = false`, by `saw2W_zero`, and the
certificate refutes every alternative. A checked certificate refutes joinability under EVERY
valuation admissible for the table (`checkCertE_sound`); the W-base pair's table `[.eng, .eng]` is
exactly the quantifier of `Layer2Slots.wbase` (`Layer2Slots.ofCertE`). The twin is
`check_cert_e` of `probes/stage441_unfold.py`. -/

/-- The kind of an atom: an engine, or a W-term over the engine atom `e` (height `≥ 1` when `pos`). -/
inductive AKind
  | eng
  | w (e : Nat) (pos : Bool)
  deriving DecidableEq, Repr

/-- An atom table: atom `n` has kind `tab[n]`. -/
abbrev ATab := List AKind

/-- **Admissible valuations** of a table: every value is head-divergent and K-free, every `.eng`
atom is an engine of cycle index `≥ 1`, every `.w e pos` atom is a W-term over the value of the
`.eng` atom `e`, of height `≥ 1` when `pos`. -/
structure Adm (y : Term) (tab : ATab) (σ : Nat → Term) : Prop where
  noHnf : ∀ n, NoHnf (σ n)
  kfree : ∀ n, KFree (σ n)
  eng : ∀ n, tab[n]? = some .eng → ∃ j b, 1 ≤ b ∧ σ n = saw2F j b y
  w : ∀ n e pos, tab[n]? = some (.w e pos) →
    tab[e]? = some .eng ∧ ∃ m, (pos = true → 1 ≤ m) ∧ σ n = saw2W m y (σ e)

/-- The round `lsym` with `Z ↦ var a`, `W ↦ var b` (`lsym`'s holes are `0`, `1`). -/
def roundAt (lsym : List STerm) (a b : Nat) : List STerm :=
  lsym.map (srename (fun n => if n = 0 then a else if n = 1 then b else n))

/-- The unfolding alternatives of the W-atom `var v` (`tab[v] = .w e pos`): its engine atom `e`,
the argument lists it may head-reduce to under `var e` — the zero tower `[A₁, A₂]`
(`saw2W_zero`) when `pos = false`, then the successor round (`roundAt lsym e tab.length`,
`saw2W_succ`) — and the table extended by the fresh atom `tab.length` of kind `.w e false`
(always appended). `none` for an atom that is not a W-atom. -/
def wAltsE (ysym : STerm) (lsym : List STerm) (tab : ATab) (v : Nat) :
    Option (Nat × List (List STerm) × ATab) :=
  match tab[v]? with
  | some (.w e pos) =>
    let succ := roundAt lsym e tab.length
    let A₁ : STerm := .app (.app ysym (.app (.app .S .S) ysym)) (.var e)
    let A₂ : STerm := .app (.app ysym (.var e)) A₁
    some (e, if pos then [succ] else [[A₁, A₂], succ], tab ++ [.w e false])
  | _ => none

/-- The unfolding of the engine atom `var e` (`tab[e] = .eng`) by the round: the round
`roundAt lsym tab.length (tab.length + 1)` under the fresh engine atom `tab.length`, and the table
extended by `.eng` and `.w tab.length true`. `none` for an atom that is not an engine atom. -/
def engAlt (lsym : List STerm) (tab : ATab) (e : Nat) : Option (List STerm × ATab) :=
  match tab[e]? with
  | some .eng => some (roundAt lsym tab.length (tab.length + 1), tab ++ [.eng, .w tab.length true])
  | _ => none

/-- The fuel of the engine-unfolding W-base route (`Layer2Slots.ofCertE`). -/
def fuelE : Nat := 12

mutual
/-- **The certificate checker over an atom table**: `checkCert`'s rules read over `tab`
(`engShift` requires both heads to be `.eng` atoms; `unfoldL`/`unfoldR` use `wAltsE` and check the
alternatives under the extended table), and the engine-unfolding rules `unfoldEL c`/`unfoldER c`:
the head of that side is an `.eng` atom; it becomes the fresh engine atom applied to the round and
the old arguments (`engAlt`), and `c` is checked under the extended table. Fuel as `checkCert`. -/
def checkCertE (D : List Nat) (q : Nat) (ysym : STerm) (lsym : List STerm) (tab : ATab) (fuel : Nat)
    (x x' : STerm) : Cert → Bool
  | .arity =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf k _), some (.hnf k' _) => k != k'
    | _, _ => false
  | .hnfVsDiv =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf _ _), some (.div _ _) => true
    | some (.div _ _), some (.hnf _ _) => true
    | _, _ => false
  | .engShift =>
    match sKind 200 x, sKind 200 x' with
    | some (.div h as), some (.div h' as') =>
      tab[h]? == some .eng && tab[h']? == some .eng &&
        D.contains ((max as.length as'.length - min as.length as'.length) % q)
    | _, _ => false
  | .hnfArg i c =>
    match sKind 200 x, sKind 200 x' with
    | some (.hnf k as), some (.hnf k' as') =>
      k == k' && decide (i < k) && checkCertE D q ysym lsym tab fuel (as.getD i .S) (as'.getD i .S) c
    | _, _ => false
  | .peel i c =>
    match fuel, sKind 200 x, sKind 200 x' with
    | f + 1, some (.div _ as), some (.div _ as') =>
      decide (i < min as.length as'.length) &&
        checkCertE D q ysym lsym tab f ((as.drop (as.length - min as.length as'.length)).getD i .S)
          ((as'.drop (as'.length - min as.length as'.length)).getD i .S) c
    | _, _, _ => false
  | .unfoldL cs =>
    match fuel, sKind 200 x with
    | f + 1, some (.div v as) =>
      match wAltsE ysym lsym tab v with
      | some (e, alts, tab') => checkAltsE D q ysym lsym tab' f true e as x' alts cs
      | none => false
    | _, _ => false
  | .unfoldR cs =>
    match fuel, sKind 200 x' with
    | f + 1, some (.div v as) =>
      match wAltsE ysym lsym tab v with
      | some (e, alts, tab') => checkAltsE D q ysym lsym tab' f false e as x alts cs
      | none => false
    | _, _ => false
  | .ehnfVsDiv w =>
    -- Scrutinee order as in `checkCert` (`eKind` first; see there).
    match eKind x' w, sKind 200 x with
    | some (.ediv _ _ _), some (.hnf _ _) => true
    | _, _ =>
      match eKind x w, sKind 200 x' with
      | some (.ediv _ _ _), some (.hnf _ _) => true
      | _, _ => false
  | .epeel i c wl wr =>
    match fuel, dSide x wl, dSide x' wr with
    | f + 1, some (_, as), some (_, as') =>
      decide (i < min as.length as'.length) &&
        checkCertE D q ysym lsym tab f ((as.drop (as.length - min as.length as'.length)).getD i .S)
          ((as'.drop (as'.length - min as.length as'.length)).getD i .S) c
    | _, _, _ => false
  | .unfoldEL c =>
    match fuel, sKind 200 x with
    | f + 1, some (.div v as) =>
      match engAlt lsym tab v with
      | some (round, tab') => checkCertE D q ysym lsym tab' f (sapps (.var tab.length) (round ++ as)) x' c
      | none => false
    | _, _ => false
  | .unfoldER c =>
    match fuel, sKind 200 x' with
    | f + 1, some (.div v as) =>
      match engAlt lsym tab v with
      | some (round, tab') => checkCertE D q ysym lsym tab' f x (sapps (.var tab.length) (round ++ as)) c
      | none => false
    | _, _ => false

/-- Every alternative is refuted by its certificate under the table `tab` (as `checkAlts`). -/
def checkAltsE (D : List Nat) (q : Nat) (ysym : STerm) (lsym : List STerm) (tab : ATab) (fuel : Nat)
    (left : Bool) (e : Nat) (args : List STerm) (other : STerm) : List (List STerm) → List Cert → Bool
  | [], [] => true
  | alt :: alts, c :: cs =>
    (if left then checkCertE D q ysym lsym tab fuel (sapps (.var e) (alt ++ args)) other c
      else checkCertE D q ysym lsym tab fuel other (sapps (.var e) (alt ++ args)) c) &&
      checkAltsE D q ysym lsym tab fuel left e args other alts cs
  | _, _ => false
end

-- Smoke tests. (a) The `q = 2` trailing argument `y = S S (S S S (S (S (S (S S)))) S)` (i 5095 of the
-- (E5) census, one of the five `q = 2` y that no Stage 434–440 route certifies): the W-base pair is
-- refuted by peeling the outermost items (`y Z a` against the last round slot of `Z'`), unfolding the
-- left engine twice and peeling an engine-round slot against an `S`-hnf of the right; one unfolding, or
-- fuel 3, is not enough. (b) A `.w e false` atom must have its zero alternative refuted: a certificate
-- listing only one alternative is refused (accepted when the atom is `.w e true`), and so is an
-- engine unfolding of a W-atom or a W-unfolding of an engine atom. (c) `checkCert` refuses the new
-- constructors.
section
set_option maxRecDepth 8000
private def u5095Sym : STerm :=
  .app (.app .S .S) (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S (.app .S (.app .S .S))))) .S)
private def u5095Lsym : List STerm :=
  [.var 1, .app (.app (.app (.app (.app (.app .S .S) .S) (.app .S (.app .S (.app .S (.app .S .S))))) .S)
    (.var 0)) (.var 1)]
private def u5095Cert : Cert := .peel 1 (.unfoldEL (.unfoldEL (.peel 0 .hnfVsDiv)))
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .eng] fuelE (wbaseLeft u5095Sym) (wbaseRight1 u5095Sym)
    u5095Cert = true := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .eng] 3 (wbaseLeft u5095Sym) (wbaseRight1 u5095Sym)
    u5095Cert = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .eng] fuelE (wbaseLeft u5095Sym) (wbaseRight1 u5095Sym)
    (.peel 1 (.unfoldEL (.peel 0 .hnfVsDiv))) = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .eng] fuelE (wbaseLeft u5095Sym) (wbaseRight1 u5095Sym)
    (.peel 1 (.unfoldEL (.unfoldEL (.peel 0 .arity)))) = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 false] 1 (.var 1) .S
    (.unfoldL [.hnfVsDiv, .hnfVsDiv]) = true := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 false] 1 (.var 1) .S
    (.unfoldL [.hnfVsDiv]) = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 true] 1 (.var 1) .S
    (.unfoldL [.hnfVsDiv]) = true := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 true] 1 .S (.var 1)
    (.unfoldER .hnfVsDiv) = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 true] 1 .S (.var 0)
    (.unfoldR [.hnfVsDiv]) = false := by decide
example : checkCertE [] 2 u5095Sym u5095Lsym [.eng, .w 0 true] 1 .S (.var 0)
    (.unfoldER .hnfVsDiv) = true := by decide
example : checkCert [] 2 u5095Sym u5095Lsym fuelE (wbaseLeft u5095Sym) (wbaseRight1 u5095Sym)
    u5095Cert = false := by decide
example : checkCert [] 2 u5095Sym u5095Lsym 1 .S (.var 0) (.unfoldER .hnfVsDiv) = false := by decide
end

/-! ### Soundness of `checkCertE`

The invariant is that every hole of both sides is below `tab.length`, so the fresh atoms of an
unfolding are holes no side mentions: extending the valuation there changes no side's value
(`subst_eq_of_agree`), and the induction passes from `(tab, σ)` to the extended `(tab', σ')`. -/

/-- A spine's holes are those of its head and of its arguments. -/
theorem STerm.maxVar_sapps_iff {n : Nat} : ∀ {t : STerm} {l : List STerm},
    (sapps t l).maxVar ≤ n ↔ t.maxVar ≤ n ∧ ∀ a ∈ l, a.maxVar ≤ n
  | t, [] => by simp [sapps]
  | t, a :: as => by
    rw [sapps, STerm.maxVar_sapps_iff]
    simp only [STerm.maxVar, Nat.max_le, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- The spine of a term has no new holes. -/
theorem sspine_maxVar {t : STerm} {n : Nat} (h : t.maxVar ≤ n) :
    (sspine t).1.maxVar ≤ n ∧ ∀ a ∈ (sspine t).2, a.maxVar ≤ n :=
  STerm.maxVar_sapps_iff.mp (by rw [sspine_sapps]; exact h)

/-- A symbolic head step creates no new holes. -/
theorem sHeadStep?_maxVar {t u : STerm} {n : Nat} (h : sHeadStep? t = some u) (ht : t.maxVar ≤ n) :
    u.maxVar ≤ n := by
  fun_induction sHeadStep? t generalizing u with
  | case1 f g x =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [STerm.maxVar] at ht ⊢
    omega
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [STerm.maxVar, Nat.max_le] at ht ⊢
    exact ⟨ih hv ht.1, ht.2⟩
  | case3 => simp at h
  | case4 => simp at h

/-- Symbolic head steps create no new holes. -/
theorem sHeadStepsN_maxVar {m : Nat} {t u : STerm} {n : Nat} (h : sHeadStepsN m t = some u)
    (ht : t.maxVar ≤ n) : u.maxVar ≤ n := by
  induction m generalizing t with
  | zero =>
    simp only [sHeadStepsN, Option.some.injEq] at h
    exact h ▸ ht
  | succ m ih =>
    simp only [sHeadStepsN, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hm⟩ := h
    exact ih hm (sHeadStep?_maxVar hv ht)

/-- A `div` kind's atom and arguments are holes of the term. -/
theorem sKind_div_maxVar {fuel : Nat} {t : STerm} {h n : Nat} {as : List STerm}
    (hk : sKind fuel t = some (.div h as)) (ht : t.maxVar ≤ n) : h < n ∧ ∀ a ∈ as, a.maxVar ≤ n := by
  induction fuel generalizing t with
  | zero => simp [sKind] at hk
  | succ m ih =>
    have hsp := sspine_maxVar ht
    rcases hs : sspine t with ⟨_ | hd | _, as₀⟩
    · simp only [sKind, hs] at hk
      split at hk
      · simp at hk
      · split at hk
        · rename_i u hu
          exact ih hk (sHeadStep?_maxVar hu ht)
        · simp at hk
    · simp only [sKind, hs, Option.some.injEq, SKind.div.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [hs] at hsp
      simp only [STerm.maxVar] at hsp
      exact ⟨by omega, hsp.2⟩
    · simp [sKind, hs] at hk

/-- An `hnf` kind's arguments have no new holes. -/
theorem sKind_hnf_maxVar {fuel : Nat} {t : STerm} {k n : Nat} {as : List STerm}
    (hk : sKind fuel t = some (.hnf k as)) (ht : t.maxVar ≤ n) : ∀ a ∈ as, a.maxVar ≤ n := by
  induction fuel generalizing t with
  | zero => simp [sKind] at hk
  | succ m ih =>
    have hsp := sspine_maxVar ht
    rcases hs : sspine t with ⟨_ | hd | _, as₀⟩
    · simp only [sKind, hs] at hk
      split at hk
      · simp only [Option.some.injEq, SKind.hnf.injEq] at hk
        obtain ⟨-, rfl⟩ := hk
        rw [hs] at hsp
        exact hsp.2
      · split at hk
        · rename_i u hu
          exact ih hk (sHeadStep?_maxVar hu ht)
        · simp at hk
    · simp [sKind, hs] at hk
    · simp [sKind, hs] at hk

/-- An `ediv` kind's items have no new holes. -/
theorem eKind_maxVar {t : STerm} {w w' : EWitness} {eng : STerm} {as : List STerm} {n : Nat}
    (h : eKind t w = some (.ediv eng as w')) (ht : t.maxVar ≤ n) : ∀ a ∈ as, a.maxVar ≤ n := by
  cases w with
  | plain w =>
    rw [eKind.eq_1] at h
    split at h
    · rename_i T u hT hu
      split at h
      · simp only [Option.some.injEq, SKind.ediv.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact fun a ha => (sspine_maxVar (sHeadStepsN_maxVar hu ht)).2 a (List.mem_of_mem_drop ha)
      · simp at h
    · simp at h
  | ctx w =>
    rw [eKind.eq_2] at h
    split at h
    · rename_i T u hT hu
      split at h
      · simp only [Option.some.injEq, SKind.ediv.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact fun a ha => (sspine_maxVar (sHeadStepsN_maxVar hu ht)).2 a (List.mem_of_mem_drop ha)
      · simp at h
    · simp at h

/-- A divergent side's items have no new holes. -/
theorem dSide_maxVar {x : STerm} {w : Option EWitness} {e : STerm} {as : List STerm} {n : Nat}
    (h : dSide x w = some (e, as)) (hx : x.maxVar ≤ n) : ∀ a ∈ as, a.maxVar ≤ n := by
  cases w with
  | none =>
    simp only [dSide] at h
    split at h
    · rename_i v as₀ hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (sKind_div_maxVar hk hx).2
    · simp at h
  | some w =>
    simp only [dSide] at h
    split at h
    · rename_i eng as₀ w' hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact eKind_maxVar hk hx
    · simp at h

/-- An item of a list of terms with holes below `n` (or the default `S`) has holes below `n`. -/
theorem getElem?_getD_maxVar {as : List STerm} {n : Nat} (h : ∀ a ∈ as, a.maxVar ≤ n) (i : Nat) :
    (as[i]?.getD .S).maxVar ≤ n := by
  rcases hi : as[i]? with _ | a
  · simp [STerm.maxVar]
  · exact h a (List.mem_of_getElem? hi)

/-- `getD` form of `getElem?_getD_maxVar`. -/
theorem STerm.getD_maxVar {as : List STerm} {n : Nat} (h : ∀ a ∈ as, a.maxVar ≤ n) (i : Nat) :
    (as.getD i .S).maxVar ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  exact getElem?_getD_maxVar h i

/-- Renaming the holes into `[0, n)` leaves holes below `n`. -/
theorem STerm.srename_maxVar {f : Nat → Nat} {n : Nat} :
    ∀ {t : STerm}, (∀ i, i < t.maxVar → f i < n) → (srename f t).maxVar ≤ n
  | .S, _ => Nat.zero_le _
  | .var i, h => by
    have := h i (by simp [STerm.maxVar])
    simp only [srename, STerm.maxVar]
    omega
  | .app a b, h => by
    simp only [srename, STerm.maxVar, Nat.max_le]
    exact ⟨STerm.srename_maxVar (fun i hi => h i (by simp only [STerm.maxVar]; omega)),
      STerm.srename_maxVar (fun i hi => h i (by simp only [STerm.maxVar]; omega))⟩

/-- The renamed round has its holes among `a`, `b`. -/
theorem roundAt_maxVar {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {a b n : Nat} (ha : a < n)
    (hb : b < n) : ∀ t ∈ roundAt lsym a b, t.maxVar ≤ n := by
  intro t ht
  simp only [roundAt, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  apply STerm.srename_maxVar
  intro i hi
  have := hlv t₀ ht₀
  rcases i with _ | _ | i
  · simpa using ha
  · simpa using hb
  · omega

/-- The renamed round instantiates to the round of the atoms' values. -/
theorem roundAt_subst {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (σ : Nat → Term) (a b : Nat) :
    (roundAt lsym a b).map (subst σ) = lOf lsym (σ a) (σ b) := by
  simp only [roundAt, lOf, List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, subst_srename]
  apply subst_eq_of_agree
  intro n hn
  have := hlv t ht
  rcases n with _ | _ | n
  · simp [σ₂]
  · simp [σ₂]
  · omega

/-! #### Admissible valuations under extension -/

/-- The table extended by one atom. -/
theorem ATab.getElem?_push {tab : ATab} {k : AKind} {n : Nat} :
    (tab ++ [k])[n]? = if n < tab.length then tab[n]? else if n = tab.length then some k else none := by
  split
  · exact List.getElem?_append_left ‹_›
  · rw [List.getElem?_append_right (by omega)]
    split
    · subst ‹n = _›
      simp
    · rw [List.getElem?_eq_none]
      simp only [List.length_singleton]
      omega

/-- A table entry is below the table's length. -/
theorem ATab.lt_of_getElem?_tab {tab : ATab} {n : Nat} {k : AKind} (h : tab[n]? = some k) : n < tab.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- **Extending an admissible valuation** by one fresh atom (index `tab.length`) of kind `k`, whose
value `t` satisfies the kind's condition, gives an admissible valuation of the extended table. -/
theorem Adm.push {y : Term} {tab : ATab} {σ : Nat → Term} (hA : Adm y tab σ) {k : AKind} {t : Term}
    (hN : NoHnf t) (hK : KFree t) (hke : k = .eng → ∃ j b, 1 ≤ b ∧ t = saw2F j b y)
    (hkw : ∀ e pos, k = .w e pos →
      tab[e]? = some .eng ∧ ∃ m, (pos = true → 1 ≤ m) ∧ t = saw2W m y (σ e)) :
    Adm y (tab ++ [k]) (upd σ tab.length t) where
  noHnf n := by
    by_cases hn : n = tab.length
    · subst hn; rw [upd_self]; exact hN
    · rw [upd_ne _ hn]; exact hA.noHnf n
  kfree n := by
    by_cases hn : n = tab.length
    · subst hn; rw [upd_self]; exact hK
    · rw [upd_ne _ hn]; exact hA.kfree n
  eng n hn := by
    rw [ATab.getElem?_push] at hn
    split at hn
    · rw [upd_ne _ (by omega)]; exact hA.eng n hn
    · split at hn
      · subst ‹n = _›; rw [upd_self]; exact hke (Option.some.inj hn)
      · simp at hn
  w n e pos hn := by
    have keep : ∀ e, tab[e]? = some AKind.eng →
        (tab ++ [k])[e]? = some .eng ∧ upd σ tab.length t e = σ e := by
      intro e he
      have := ATab.lt_of_getElem?_tab he
      exact ⟨by rw [ATab.getElem?_push, if_pos this, he], upd_ne _ (by omega)⟩
    rw [ATab.getElem?_push] at hn
    split at hn
    · obtain ⟨he, m, hm, hv⟩ := hA.w n e pos hn
      obtain ⟨he', hσe⟩ := keep e he
      exact ⟨he', m, hm, by rw [upd_ne _ (by omega), hσe]; exact hv⟩
    · split at hn
      · subst ‹n = _›
        obtain ⟨he, m, hm, hv⟩ := hkw e pos (Option.some.inj hn)
        obtain ⟨he', hσe⟩ := keep e he
        exact ⟨he', m, hm, by rw [upd_self, hσe]; exact hv⟩
      · simp at hn

/-- `engAlt` unfolds an engine atom into the renamed round at the two fresh atoms. -/
theorem engAlt_spec {lsym : List STerm} {tab tab' : ATab} {e : Nat} {round : List STerm}
    (h : engAlt lsym tab e = some (round, tab')) :
    tab[e]? = some .eng ∧ round = roundAt lsym tab.length (tab.length + 1) ∧
      tab' = tab ++ [.eng, .w tab.length true] := by
  unfold engAlt at h
  split at h
  · rename_i he
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨he, h.1.symm, h.2.symm⟩
  · simp at h

section
variable {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
  (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
include hR hlv

/-- **Engine unfolding is sound**: under an admissible valuation, the engine atom `e` head-reduces
to the fresh engine atom under the renamed round, for an admissible extension `σ'` of `σ` to the
two fresh atoms (`saw2F_round_any`: the engine after the round and its W-term `W(b₁, …)`, `b₁ ≥ 1`). -/
theorem engAlt_sound {tab : ATab} {σ : Nat → Term} (hA : Adm y tab σ) {e : Nat} (he : tab[e]? = some .eng) :
    ∃ σ', Adm y (tab ++ [.eng, .w tab.length true]) σ' ∧ (∀ n < tab.length, σ' n = σ n) ∧
      HeadSteps (σ' e) (apps (σ' tab.length) ((roundAt lsym tab.length (tab.length + 1)).map (subst σ'))) := by
  obtain ⟨j, b, hb, hσ⟩ := hA.eng e he
  obtain ⟨j₁, b₁, hb₁, hs⟩ := saw2F_round_any hR j b hb
  have hF := saw2F_noHnf hR j₁ b₁
  have hFk := saw2F_kfree j₁ b₁ hR.kfree
  have hA1 := hA.push (k := .eng) hF hFk (fun _ => ⟨j₁, b₁, hb₁, rfl⟩) (fun _ _ h => by cases h)
  have hA2 := hA1.push (k := .w tab.length true) (t := saw2W b₁ y (saw2F j₁ b₁ y))
    (saw2W_noHnf hR b₁ hF hFk) (saw2W_kfree b₁ hR.kfree hFk) (fun h => by cases h)
    (fun e' pos h => by
      cases h
      exact ⟨by simp, b₁, fun _ => hb₁, by rw [upd_self]⟩)
  have hlen : (tab ++ [AKind.eng]).length = tab.length + 1 := by simp
  rw [hlen, List.append_assoc] at hA2
  have hel := ATab.lt_of_getElem?_tab he
  refine ⟨_, hA2, fun n hn => by rw [upd_ne _ (by omega), upd_ne _ (by omega)], ?_⟩
  rw [roundAt_subst hlv, upd_ne _ (by omega), upd_ne _ (by omega), upd_ne _ (by omega), upd_self,
    upd_self, hσ]
  exact hs

variable {ysym : STerm} (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
include hy hy'

/-- **W-unfolding is sound**: under an admissible valuation, the W-atom `v` head-reduces to its
engine atom under ONE of the alternatives of `wAltsE`, for an admissible extension `σ'` of `σ` to
the fresh atom (`saw2W_zero` for height `0`, possible only when `pos = false`; `saw2W_succ` for
height `m' + 1`, the fresh atom taking `W(m', …)`). Also: the table grows by one, the engine atom
is old, and the alternatives have their holes below the extended table's length. -/
theorem wAltsE_sound {tab tab' : ATab} {σ : Nat → Term} (hA : Adm y tab σ) {v e : Nat}
    {alts : List (List STerm)} (hw : wAltsE ysym lsym tab v = some (e, alts, tab')) :
    tab'.length = tab.length + 1 ∧ e < tab.length ∧
      (∀ alt ∈ alts, ∀ a ∈ alt, a.maxVar ≤ tab.length + 1) ∧
      ∃ alt ∈ alts, ∃ σ', Adm y tab' σ' ∧ (∀ n < tab.length, σ' n = σ n) ∧
        HeadSteps (σ' v) (apps (σ' e) (alt.map (subst σ'))) := by
  unfold wAltsE at hw
  split at hw
  · rename_i e₀ pos hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    obtain ⟨he, m, hm, hσv⟩ := hA.w v e₀ pos hv
    have hel := ATab.lt_of_getElem?_tab he
    have hvl := ATab.lt_of_getElem?_tab hv
    refine ⟨by simp, hel, ?_, ?_⟩
    · have hsucc := roundAt_maxVar hlv (lsym := lsym) (a := e₀) (b := tab.length) (n := tab.length + 1)
        (by omega) (by omega)
      intro alt halt a ha
      cases pos <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil,
        or_false] at halt
      · rcases halt with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp only [STerm.maxVar, hy] <;> omega
        · exact hsucc a ha
      · subst halt
        exact hsucc a ha
    · have hys : ∀ σ' : Nat → Term, subst σ' ysym = y := fun σ' => (subst_closed hy σ' _).trans hy'
      rcases m with _ | m
      · -- height 0: the zero tower (only when `pos = false`)
        cases pos
        · have hA' := hA.push (k := .w e₀ false) (t := saw2W 0 y (σ e₀)) (saw2W_noHnf hR 0 (hA.noHnf e₀)
            (hA.kfree e₀)) (saw2W_kfree 0 hR.kfree (hA.kfree e₀)) (fun h => by cases h)
            (fun e' pos' h => by cases h; exact ⟨he, 0, by simp, rfl⟩)
          refine ⟨_, List.mem_cons_self, _, hA', fun n hn => upd_ne _ (by omega), ?_⟩
          rw [upd_ne _ (by omega), upd_ne _ (by omega), hσv]
          simp only [List.map_cons, List.map_nil, subst, hys, upd_ne _ (show e₀ ≠ tab.length by omega)]
          exact saw2W_zero y (σ e₀)
        · exact absurd (hm rfl) (by omega)
      · -- height `m + 1`: the successor round, the fresh atom taking `W(m, …)`
        have hA' := hA.push (k := .w e₀ false) (t := saw2W m y (σ e₀)) (saw2W_noHnf hR m (hA.noHnf e₀)
          (hA.kfree e₀)) (saw2W_kfree m hR.kfree (hA.kfree e₀)) (fun h => by cases h)
          (fun e' pos' h => by cases h; exact ⟨he, m, by simp, rfl⟩)
        have hmem : roundAt lsym e₀ tab.length ∈ (if pos = true then [roundAt lsym e₀ tab.length] else
            [[STerm.app (.app ysym (.app (.app .S .S) ysym)) (.var e₀),
              .app (.app ysym (.var e₀)) (.app (.app ysym (.app (.app .S .S) ysym)) (.var e₀))],
              roundAt lsym e₀ tab.length]) := by
          cases pos <;> simp
        refine ⟨_, hmem, _, hA', fun n hn => upd_ne _ (by omega), ?_⟩
        rw [roundAt_subst hlv, upd_ne _ (by omega), upd_ne _ (by omega), upd_self, hσv]
        exact saw2W_succ hR m (σ e₀)
  · simp at hw

end

/-- **Transfer along an unfolding**: if the side `x` is the atom `v` under `as` and `σ' v`
head-reduces to `σ' h` under the instantiated `alt`, where `σ'` agrees with `σ` below a bound on
both sides' holes, then convertibility of the sides under `σ` gives convertibility of the unfolded
side `h (alt ++ as)` with the other side under `σ'`. -/
theorem unfold_transfer {σ σ' : Nat → Term} {L h v : Nat} {x x' : STerm} {as alt : List STerm}
    (hx : sKind 200 x = some (.div v as)) (hxL : x.maxVar ≤ L) (hx'L : x'.maxVar ≤ L)
    (hag : ∀ n < L, σ' n = σ n) (hs : HeadSteps (σ' v) (apps (σ' h) (alt.map (subst σ'))))
    (hJ : Joinable (subst σ x) (subst σ x')) :
    Joinable (subst σ' (sapps (.var h) (alt ++ as))) (subst σ' x') := by
  rw [subst_eq_of_agree (τ := σ') (fun n hn => (hag n (by omega)).symm),
    subst_eq_of_agree (t := x') (τ := σ') (fun n hn => (hag n (by omega)).symm)] at hJ
  refine hJ.of_headSteps ?_ (HeadSteps.refl _)
  rw [subst_sapps, List.map_append, apps_append]
  exact (sKind_div_sound hx).trans (hs.congApps _)

/-! #### The rules under an atom table -/

/-- The aligned arguments of two divergent spines: convertible spines have convertible aligned
items (the semantic step of `peel` and `epeel`). -/
theorem certE_peel_core {σ : Nat → Term} {x x' : STerm} {E E' : Term} {as as' : List STerm} {i : Nat}
    (hE : NoHnf E) (hE' : NoHnf E') (hs : HeadSteps (subst σ x) (apps E (as.map (subst σ))))
    (hs' : HeadSteps (subst σ x') (apps E' (as'.map (subst σ)))) (hi : i < min as.length as'.length)
    (h : Joinable (subst σ x) (subst σ x')) :
    Joinable (subst σ (as[as.length - min as.length as'.length + i]?.getD .S))
      (subst σ (as'[as'.length - min as.length as'.length + i]?.getD .S)) := by
  have := joinable_aligned hE hE' (h.of_headSteps hs hs') (i := i) (by simp only [List.length_map]; omega)
  simp only [List.length_map, ← List.map_drop, getD_map_subst] at this
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using this

section
variable {D : List Nat} {q : Nat} {ysym : STerm} {lsym : List STerm} {tab : ATab} {fuel : Nat}
  {x x' : STerm}

/-- The leaf rules `arity`, `hnfVsDiv`, `ehnfVsDiv` of `checkCertE` are those of `checkCert`. -/
theorem checkCertE_arity : checkCertE D q ysym lsym tab fuel x x' .arity = checkCert D q ysym lsym fuel x x' .arity := by
  simp only [checkCertE, checkCert]

theorem checkCertE_hnfVsDiv :
    checkCertE D q ysym lsym tab fuel x x' .hnfVsDiv = checkCert D q ysym lsym fuel x x' .hnfVsDiv := by
  simp only [checkCertE, checkCert]

theorem checkCertE_ehnfVsDiv {w : EWitness} :
    checkCertE D q ysym lsym tab fuel x x' (.ehnfVsDiv w) = checkCert D q ysym lsym fuel x x' (.ehnfVsDiv w) := by
  simp only [checkCertE, checkCert]

/-- The `checkAltsE` twin of `checkAlts_mem`. -/
theorem checkAltsE_mem {left : Bool} {e : Nat} {args : List STerm} {other : STerm} :
    ∀ {alts : List (List STerm)} {cs : List Cert},
    checkAltsE D q ysym lsym tab fuel left e args other alts cs = true → ∀ alt ∈ alts, ∃ c ∈ cs,
      (if left then checkCertE D q ysym lsym tab fuel (sapps (.var e) (alt ++ args)) other c
        else checkCertE D q ysym lsym tab fuel other (sapps (.var e) (alt ++ args)) c) = true
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], h, _, _ => by simp [checkAltsE] at h
  | a :: alts, c :: cs, h, alt, ha => by
    simp only [checkAltsE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨c, List.mem_cons_self, h.1⟩
    · obtain ⟨c', hc', h'⟩ := checkAltsE_mem h.2 alt ha
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

variable {y : Term} {σ : Nat → Term}

/-- `engShift` under a table: both heads are `.eng` atoms, hence engines of cycle index `≥ 1`
(`Adm`), refuted by `not_joinable_engines`. -/
theorem certE_engShift_sound {l : Term → Term → List Term} (hR : Layer2Round y l q)
    (hD : ∀ d ∈ D, ShiftAt y d) (hA : Adm y tab σ)
    (hc : checkCertE D q ysym lsym tab fuel x x' .engShift = true) : ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCertE, hx, hx'] at hc
  obtain ⟨⟨hv, hv'⟩, hd⟩ := hc
  obtain ⟨j₀, b₀, hb₀, e₀⟩ := hA.eng v hv
  obtain ⟨j₁, b₁, hb₁, e₁⟩ := hA.eng v' hv'
  intro h
  have := h.of_headSteps (sKind_div_sound hx) (sKind_div_sound hx')
  rw [e₀, e₁] at this
  exact not_joinable_engines hR (hD _ hd) hb₀ hb₁ _ _ (by simp only [List.length_map]) this

/-- `hnfArg` under a table, given its sub-certificate for sides with holes below `n`. -/
theorem certE_hnfArg_sound {n i : Nat} {c : Cert} (hxL : x.maxVar ≤ n) (hx'L : x'.maxVar ≤ n)
    (ih : ∀ x x', x.maxVar ≤ n → x'.maxVar ≤ n → checkCertE D q ysym lsym tab fuel x x' c = true →
      ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCertE D q ysym lsym tab fuel x x' (.hnfArg i c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCertE, hx, hx'] at hc
  obtain ⟨⟨rfl, hi⟩, hc⟩ := hc
  obtain ⟨hk, hl, hs⟩ := sKind_hnf_sound (σ := σ) hx
  obtain ⟨-, hl', hs'⟩ := sKind_hnf_sound (σ := σ) hx'
  intro h
  have hj := joinable_hnf_args (by simp only [List.length_map]; omega)
    (by simp only [List.length_map]; omega) (h.of_headSteps hs hs')
  have := hj.getD i (by simp only [List.length_map]; omega)
  rw [getD_map_subst, getD_map_subst] at this
  exact ih _ _ (STerm.getD_maxVar (sKind_hnf_maxVar hx hxL) i) (STerm.getD_maxVar (sKind_hnf_maxVar hx' hx'L) i) hc this

/-- `peel` under a table, given its sub-certificate for sides with holes below `n`. -/
theorem certE_peel_sound (hA : Adm y tab σ) {n f i : Nat} {c : Cert} (hxL : x.maxVar ≤ n)
    (hx'L : x'.maxVar ≤ n)
    (ih : ∀ x x', x.maxVar ≤ n → x'.maxVar ≤ n → checkCertE D q ysym lsym tab f x x' c = true →
      ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.peel i c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ <;>
    rcases hx' : sKind 200 x' with _ | ⟨k', as'⟩ | ⟨v', as'⟩ <;>
    simp [checkCertE, hx, hx'] at hc
  obtain ⟨hi, hc⟩ := hc
  exact fun h => ih _ _ (getElem?_getD_maxVar (sKind_div_maxVar hx hxL).2 _)
    (getElem?_getD_maxVar (sKind_div_maxVar hx' hx'L).2 _) hc
    (certE_peel_core (hA.noHnf v) (hA.noHnf v') (sKind_div_sound hx) (sKind_div_sound hx') hi h)

/-- `epeel` under a table, given its sub-certificate for sides with holes below `n`. -/
theorem certE_epeel_sound (hA : Adm y tab σ) {n f i : Nat} {c : Cert} {wl wr : Option EWitness}
    (hxL : x.maxVar ≤ n) (hx'L : x'.maxVar ≤ n)
    (ih : ∀ x x', x.maxVar ≤ n → x'.maxVar ≤ n → checkCertE D q ysym lsym tab f x x' c = true →
      ¬ Joinable (subst σ x) (subst σ x'))
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.epeel i c wl wr) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : dSide x wl with _ | ⟨e, as⟩ <;>
    rcases hx' : dSide x' wr with _ | ⟨e', as'⟩ <;>
    simp [checkCertE, hx, hx'] at hc
  obtain ⟨hi, hc⟩ := hc
  obtain ⟨hs, hE⟩ := dSide_sound hA.noHnf hA.kfree (σ := σ) hx
  obtain ⟨hs', hE'⟩ := dSide_sound hA.noHnf hA.kfree (σ := σ) hx'
  exact fun h => ih _ _ (getElem?_getD_maxVar (dSide_maxVar hx hxL) _)
    (getElem?_getD_maxVar (dSide_maxVar hx' hx'L) _) hc (certE_peel_core hE hE' hs hs' hi h)

/-- The induction hypothesis of `checkCertE_sound` for one certificate at fuel `f`: sound under
every admissible table and valuation. -/
def CertESound (y : Term) (D : List Nat) (q : Nat) (ysym : STerm) (lsym : List STerm) (f : Nat) (c : Cert) :
    Prop :=
  ∀ tab σ x x', Adm y tab σ → x.maxVar ≤ tab.length → x'.maxVar ≤ tab.length →
    checkCertE D q ysym lsym tab f x x' c = true → ¬ Joinable (subst σ x) (subst σ x')

/-- The unfolded side `var h` under `alt ++ as` has its holes below `n`. -/
theorem certE_unfolded_maxVar {h n : Nat} {alt as : List STerm} (hh : h < n) (halt : ∀ a ∈ alt, a.maxVar ≤ n)
    (has : ∀ a ∈ as, a.maxVar ≤ n) : (sapps (.var h) (alt ++ as)).maxVar ≤ n :=
  STerm.maxVar_sapps_iff.mpr ⟨by simp only [STerm.maxVar]; omega, fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact halt a ha
    · exact has a ha⟩

variable (hR : Layer2Round y (lOf lsym) q) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
  (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
include hR hy hy' hlv

/-- `unfoldL` under a table: the actual height of the W-atom selects one alternative of `wAltsE`,
refuted by its certificate under the extended table and valuation. -/
theorem certE_unfoldL_sound (hA : Adm y tab σ) {f : Nat} {cs : List Cert} (hxL : x.maxVar ≤ tab.length)
    (hx'L : x'.maxVar ≤ tab.length) (ih : ∀ c ∈ cs, CertESound y D q ysym lsym f c)
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.unfoldL cs) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ | ⟨e, as, w⟩ <;> simp [checkCertE, hx] at hc
  rcases hw : wAltsE ysym lsym tab v with _ | ⟨e, alts, tab'⟩ <;> simp [hw] at hc
  obtain ⟨hlen, he, hmv, alt, halt, σ', hA', hag, hs⟩ := wAltsE_sound hR hlv hy hy' hA hw
  obtain ⟨c, hcm, hcc⟩ := checkAltsE_mem hc alt halt
  simp only [if_true] at hcc
  have has := (sKind_div_maxVar hx hxL).2
  exact fun h => ih c hcm tab' σ' _ _ hA'
    (hlen ▸ certE_unfolded_maxVar (by omega) (hmv alt halt) (fun a ha => Nat.le_succ_of_le (has a ha)))
    (by omega) hcc (unfold_transfer hx hxL hx'L hag hs h)

/-- `unfoldR` under a table (the mirror image of `unfoldL`). -/
theorem certE_unfoldR_sound (hA : Adm y tab σ) {f : Nat} {cs : List Cert} (hxL : x.maxVar ≤ tab.length)
    (hx'L : x'.maxVar ≤ tab.length) (ih : ∀ c ∈ cs, CertESound y D q ysym lsym f c)
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.unfoldR cs) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx' : sKind 200 x' with _ | ⟨k, as⟩ | ⟨v, as⟩ | ⟨e, as, w⟩ <;> simp [checkCertE, hx'] at hc
  rcases hw : wAltsE ysym lsym tab v with _ | ⟨e, alts, tab'⟩ <;> simp [hw] at hc
  obtain ⟨hlen, he, hmv, alt, halt, σ', hA', hag, hs⟩ := wAltsE_sound hR hlv hy hy' hA hw
  obtain ⟨c, hcm, hcc⟩ := checkAltsE_mem hc alt halt
  simp only [Bool.false_eq_true, if_false] at hcc
  have has := (sKind_div_maxVar hx' hx'L).2
  exact fun h => ih c hcm tab' σ' _ _ hA' (by omega)
    (hlen ▸ certE_unfolded_maxVar (by omega) (hmv alt halt) (fun a ha => Nat.le_succ_of_le (has a ha))) hcc
    (unfold_transfer hx' hx'L hxL hag hs h.symm).symm

omit hy hy' in
/-- `unfoldEL` under a table: the engine atom at the head unfolds by the round into the fresh engine
atom (`engAlt_sound`); `c` is sound under the extended table and valuation. -/
theorem certE_unfoldEL_sound (hA : Adm y tab σ) {f : Nat} {c : Cert} (hxL : x.maxVar ≤ tab.length)
    (hx'L : x'.maxVar ≤ tab.length) (ih : CertESound y D q ysym lsym f c)
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.unfoldEL c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx : sKind 200 x with _ | ⟨k, as⟩ | ⟨v, as⟩ | ⟨e, as, w⟩ <;> simp [checkCertE, hx] at hc
  rcases he : engAlt lsym tab v with _ | ⟨round, tab'⟩ <;> simp [he] at hc
  obtain ⟨hv, rfl, rfl⟩ := engAlt_spec he
  obtain ⟨σ', hA', hag, hs⟩ := engAlt_sound hR hlv hA hv
  have has := (sKind_div_maxVar hx hxL).2
  have hlen : (tab ++ [AKind.eng, .w tab.length true]).length = tab.length + 2 := by simp
  exact fun h => ih _ σ' _ _ hA'
    (hlen ▸ certE_unfolded_maxVar (by omega) (roundAt_maxVar hlv (by omega) (by omega))
      (fun a ha => Nat.le_add_right_of_le (has a ha)))
    (by rw [hlen]; omega) hc (unfold_transfer hx hxL hx'L hag hs h)

omit hy hy' in
/-- `unfoldER` under a table (the mirror image of `unfoldEL`). -/
theorem certE_unfoldER_sound (hA : Adm y tab σ) {f : Nat} {c : Cert} (hxL : x.maxVar ≤ tab.length)
    (hx'L : x'.maxVar ≤ tab.length) (ih : CertESound y D q ysym lsym f c)
    (hc : checkCertE D q ysym lsym tab (f + 1) x x' (.unfoldER c) = true) :
    ¬ Joinable (subst σ x) (subst σ x') := by
  rcases hx' : sKind 200 x' with _ | ⟨k, as⟩ | ⟨v, as⟩ | ⟨e, as, w⟩ <;> simp [checkCertE, hx'] at hc
  rcases he : engAlt lsym tab v with _ | ⟨round, tab'⟩ <;> simp [he] at hc
  obtain ⟨hv, rfl, rfl⟩ := engAlt_spec he
  obtain ⟨σ', hA', hag, hs⟩ := engAlt_sound hR hlv hA hv
  have has := (sKind_div_maxVar hx' hx'L).2
  have hlen : (tab ++ [AKind.eng, .w tab.length true]).length = tab.length + 2 := by simp
  exact fun h => ih _ σ' _ _ hA' (by rw [hlen]; omega)
    (hlen ▸ certE_unfolded_maxVar (by omega) (roundAt_maxVar hlv (by omega) (by omega))
      (fun a ha => Nat.le_add_right_of_le (has a ha))) hc
    (unfold_transfer hx' hx'L hxL hag hs h.symm).symm

end

/-- **`checkCertE` is sound**: a certificate checked under the table `tab` refutes the
convertibility of the two sides for EVERY valuation admissible for `tab`, when both sides have
their holes below `tab.length`, `ysym` is a closed symbolic `y`, the round of `y` is the instance of
`lsym` (holes `0`, `1`) and every distance of `D` is a proved shift. By strong induction on the
size of the certificate, the table and the valuation quantified inside (an unfolding applies the
induction hypothesis at the extended table and valuation). -/
theorem checkCertE_sound {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (D : List Nat) (hD : ∀ d ∈ D, ShiftAt y d) :
    ∀ (N : Nat) (c : Cert), sizeOf c < N → ∀ (tab : ATab) (σ : Nat → Term) (fuel : Nat) (x x' : STerm),
      Adm y tab σ → x.maxVar ≤ tab.length → x'.maxVar ≤ tab.length →
      checkCertE D q ysym lsym tab fuel x x' c = true → ¬ Joinable (subst σ x) (subst σ x') := by
  intro N
  induction N with
  | zero => intro c h; omega
  | succ N ih =>
    intro c hN tab σ fuel x x' hA hxL hx'L hc
    cases c with
    | arity => exact cert_arity_sound (by rwa [checkCertE_arity] at hc)
    | hnfVsDiv => exact cert_hnfVsDiv_sound hA.noHnf hA.kfree (by rwa [checkCertE_hnfVsDiv] at hc)
    | engShift => exact certE_engShift_sound hR hD hA hc
    | hnfArg i c =>
      exact certE_hnfArg_sound hxL hx'L
        (fun x x' hx hx' => ih c (by simp at hN; omega) tab σ fuel x x' hA hx hx') hc
    | peel i c =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_peel_sound hA hxL hx'L
          (fun x x' hx hx' => ih c (by simp at hN; omega) tab σ f x x' hA hx hx') hc
    | unfoldL cs =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_unfoldL_sound hR hy hy' hlv hA hxL hx'L
          (fun c hm tab σ x x' => ih c (by have := List.sizeOf_lt_of_mem hm; simp at hN; omega) tab σ f x x') hc
    | unfoldR cs =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_unfoldR_sound hR hy hy' hlv hA hxL hx'L
          (fun c hm tab σ x x' => ih c (by have := List.sizeOf_lt_of_mem hm; simp at hN; omega) tab σ f x x') hc
    | ehnfVsDiv w => exact cert_ehnfVsDiv_sound hA.kfree (by rwa [checkCertE_ehnfVsDiv] at hc)
    | epeel i c wl wr =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_epeel_sound hA hxL hx'L
          (fun x x' hx hx' => ih c (by simp at hN; omega) tab σ f x x' hA hx hx') hc
    | unfoldEL c =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_unfoldEL_sound hR hlv hA hxL hx'L
          (fun tab σ x x' => ih c (by simp at hN; omega) tab σ f x x') hc
    | unfoldER c =>
      cases fuel with
      | zero => simp [checkCertE] at hc
      | succ f =>
        exact certE_unfoldER_sound hR hlv hA hxL hx'L
          (fun tab σ x x' => ih c (by simp at hN; omega) tab σ f x x') hc

/-- The W-base table `[.eng, .eng]` is admissible under the engine valuation (`σc` at heights
`1, 1`: atoms `0`, `1` are the engines, every other atom a W-term, head-divergent and K-free). -/
theorem adm_wbase {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
    {j b j' b' : Nat} (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    Adm y [.eng, .eng] (σc y 1 1 (saw2F j b y) (saw2F j' b' y)) where
  noHnf := σc_noHnf hR (saw2F_noHnf hR j b) (saw2F_noHnf hR j' b') (saw2F_kfree j b hR.kfree)
    (saw2F_kfree j' b' hR.kfree)
  kfree := σc_kfree hR (saw2F_kfree j b hR.kfree) (saw2F_kfree j' b' hR.kfree)
  eng n hn := σc_engine hb hb' n (ATab.lt_of_getElem?_tab hn)
  w n e pos hn := by
    match n, hn with
    | 0, hn => cases hn
    | 1, hn => cases hn
    | _ + 2, hn => simp at hn

/-- **`Layer2Slots` from an engine-unfolding certificate under proved distances `D`** (any `q`,
Stage 441): `c` refutes the closed W-base pair `wbaseLeft ysym` / `wbaseRight1 ysym` under the table
`[.eng, .eng]`, i.e. for every pair of engines (`checkCertE_sound` at the engine valuation
`adm_wbase`), then `saw2W_zero` as in `Layer2Slots.ofWCertClosed`. -/
theorem Layer2Slots.ofCertED {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) (c : Cert)
    (hc : checkCertE D q ysym lsym [.eng, .eng] fuelE (wbaseLeft ysym) (wbaseRight1 ysym) c = true) :
    Layer2Slots y (lOf lsym) q where
  wbase j b j' b' hb hb' h := by
    have hl : (wbaseLeft ysym).maxVar ≤ [AKind.eng, .eng].length := by
      simp [wbaseLeft, sapps, STerm.maxVar, hy]
    have hr : (wbaseRight1 ysym).maxVar ≤ [AKind.eng, .eng].length := by
      simp [wbaseRight1, saw2cS, STerm.maxVar, hy]
    have hn := checkCertE_sound hR ysym hy hy' hlv D hD _ c (Nat.lt_succ_self _) _ _ fuelE _ _
      (adm_wbase hR (j := j) (j' := j') hb hb') hl hr hc
    rw [wbaseLeft_subst hy hy', wbaseRight1_subst hy hy'] at hn
    exact hn ((Joinable.of_steps (saw2W_zero y _).steps).symm.trans h)

/-- **`Layer2Slots` from an engine-unfolding certificate** (any `q`, Stage 441): `Layer2Slots.ofCertED`
with no proved distances. -/
theorem Layer2Slots.ofCertE {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (c : Cert)
    (hc : checkCertE [] q ysym lsym [.eng, .eng] fuelE (wbaseLeft ysym) (wbaseRight1 ysym) c = true) :
    Layer2Slots y (lOf lsym) q :=
  Layer2Slots.ofCertED hR ysym hy hy' hlv (fun _ h => absurd h List.not_mem_nil) c hc

/-- The slot table `[eng, eng, W(b) over 0 (b ≥ 1), W(b') over 1 (b' ≥ 1)]` is admissible under `σc`
(Stage 464). -/
theorem adm_slot {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
    {j b j' b' : Nat} (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    Adm y [.eng, .eng, .w 0 true, .w 1 true] (σc y b b' (saw2F j b y) (saw2F j' b' y)) where
  noHnf := σc_noHnf hR (saw2F_noHnf hR j b) (saw2F_noHnf hR j' b') (saw2F_kfree j b hR.kfree)
    (saw2F_kfree j' b' hR.kfree)
  kfree := σc_kfree hR (saw2F_kfree j b hR.kfree) (saw2F_kfree j' b' hR.kfree)
  eng n hn := by
    match n, hn with
    | 0, _ => exact ⟨j, b, hb, rfl⟩
    | 1, _ => exact ⟨j', b', hb', rfl⟩
    | 2, hn => cases hn
    | 3, hn => cases hn
    | _ + 4, hn => simp at hn
  w n e pos hn := by
    match n, hn with
    | 0, hn => cases hn
    | 1, hn => cases hn
    | 2, hn => cases hn; exact ⟨rfl, b, fun _ => hb, by simp [σc]⟩
    | 3, hn => cases hn; exact ⟨rfl, b', fun _ => hb', by simp [σc]⟩
    | _ + 4, hn => simp at hn

/-- **One engine-unfolding layer is sound**: `checkCertE` on the slot pair under the slot table proves
`ShiftAt y d` (the `checkCertE` analogue of `layer_sound`; Stage 464). -/
theorem layerE_sound {y : Term} {lsym : List STerm} {q : Nat} (hR : Layer2Round y (lOf lsym) q)
    (ysym : STerm) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) {D : List Nat} (hD : ∀ e ∈ D, ShiftAt y e) {d s : Nat} {c : Cert}
    (hs : s + d < q) (hxL : (leftSlot lsym s).maxVar ≤ 4) (hx'L : (rightSlot lsym (s + d)).maxVar ≤ 4)
    (hc : checkCertE D q ysym lsym [.eng, .eng, .w 0 true, .w 1 true] fuelE (leftSlot lsym s)
      (rightSlot lsym (s + d)) c = true) : ShiftAt y d :=
  shiftAt_of_mismatch hR s d hs fun j b j' b' hb hb' => by
    have h := checkCertE_sound hR ysym hy hy' hlv D hD _ c (Nat.lt_succ_self _) _ _ fuelE _ _
      (adm_slot hR (j := j) (j' := j') hb hb') hxL hx'L hc
    rwa [leftSlot_subst hlv, rightSlot_subst hlv] at h

/-! ## Per-term instances

A `Saw2Term` packages an open term `T` of the 2-leaf-layer sawtooth: its trailing argument `y` with
the round `hR` and the slot mismatches `hS`, and the head reduction `hT` of `T` to the engine of a
start state `s₀` above a prefix `pre` (latest first). The four theorems are Theorem S′, the two
non-periodicity statements and canonicity, specialised to the term (as the Stage 433 instances). -/

/-- An open term of the 2-leaf-layer sawtooth with its certified round, slots and start. -/
structure Saw2Term where
  T : Term
  y : Term
  l : Term → Term → List Term
  q : Nat
  hR : Layer2Round y l q
  hS : Layer2Slots y l q
  s₀ : Nat × Nat
  pre : List Term
  hT : HeadSteps T (apps (saw2E y s₀) pre)

/-- **Theorem S′ for a term**: no engine of the term's stream is convertible with a later one. -/
theorem Saw2Term.no_recurrence (t : Saw2Term) (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E t.y (saw2St t.s₀ n)) (saw2E t.y (saw2St t.s₀ (n + p))) :=
  saw2_no_recurrence t.hR t.hS t.s₀ n p hp

/-- The term's item stream is not eventually periodic for any period `p ≥ 1`. -/
theorem Saw2Term.nonperiodic (t : Saw2Term) (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C t.y t.l t.s₀ t.pre i) (saw2C t.y t.l t.s₀ t.pre (i + p))) :=
  saw2_nonperiodic t.hR t.hS (s₀ := t.s₀) (pre := t.pre) n₀ p hp

/-- Past any item `n₀` and for every `p ≥ 1`, some item of the term's stream is not convertible
with the item `q p` later (the same slot of the block `p` rounds later). -/
theorem Saw2Term.nonperiodic_mul (t : Saw2Term) (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C t.y t.l t.s₀ t.pre i) (saw2C t.y t.l t.s₀ t.pre (i + t.q * p)) :=
  saw2_nonperiodic_mul t.hR t.hS (s₀ := t.s₀) (pre := t.pre) n₀ p hp

/-- **Canonicity for a term**: every reduct `F ds₁ ds₂` of `T` with head-divergent `F` and `|ds₂|`
the number of items after `n` rounds has `E(s_n) ~ F ds₁` and item-wise `saw2Items n ~ ds₂`. -/
theorem Saw2Term.items_canonical (t : Saw2Term) {F : Term} {ds₁ ds₂ : List Term} (n : Nat)
    (hF : NoHnf F) (hl : (saw2Items t.y t.l t.s₀ t.pre n).length = ds₂.length)
    (h2 : t.T ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E t.y (saw2St t.s₀ n)) (apps F ds₁) ∧ JoinList (saw2Items t.y t.l t.s₀ t.pre n) ds₂ :=
  saw2T_items_canonical t.hR t.hT n hF hl h2
