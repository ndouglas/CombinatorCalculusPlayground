--! # Stage 445: latent residuals are certified — `CStep`, `Certified`, `Latent`, `latent_certified`
-- A marked term is a `Ctx` (`Twins.lean`: `hole | S | app`); its holes stand for copies of an inert
-- subterm (the residuals of Stage 444). This module proves the certificate rule of the C32 twin form
-- in general and a syntactic sufficient condition for it.
--
-- **Marked steps.** `CStep` contracts an S-redex `S a b c ⟶ a c (b c)` anywhere in a marked term.
-- Its head is the constant `S`, so a hole is never inspected (only copied), and the step survives every
-- filling: `CStep.fill` and `CSteps.fill` hold for every `t` (no K-freeness needed).
--
-- **Certified.** `Certified C` says `C` reduces by marked steps to a context in which every hole is
-- applied (`AppliedHoles`); then the two twin fillings of `C` join (`twin_certified_joinable`: lift
-- both reductions by `CSteps.fill`, then `twin_fill_joinable`).
--
-- **Latent.** Every hole occurrence is either the function of an application, or the 1st or 2nd
-- argument of an S-spine `S a₁ a₂ a₃ ⋯ aₙ` with `n ≥ 3`. `LatentAt k C` reads `C` as a partial spine
-- that will receive `k` more arguments (`latentAt` is its Boolean twin, `latentAt_iff`); a hole is
-- allowed at the head when `k ≥ 1`, as the 1st argument of `S` when `k ≥ 2` and as the 2nd when
-- `k ≥ 1` (`slotOK`), and every other argument is a non-hole latent term on its own (`k = 0`).
--
-- **`latent_certified`** (innermost first, no finite-developments theorem): `Latent.spine_certified`
-- by structural recursion on `C`, generalised over the pending arguments `args` (already certified,
-- each `AppliedHoles`). An argument `x ≠ hole` is certified first and passed down as a pending
-- argument; a hole in slot 1 or 2 of a head `S` fires the head redex once, after the third argument
-- is already certified, so the copies it makes carry no latent holes (`a₃` is applied before it is
-- copied).
import CombinatorCalculusPlayground.Universality.Twins
import CombinatorCalculusPlayground.Universality.Exposure

open Ctx

-- ## Marked any-position S steps

/-- **A marked S step** anywhere in a marked term: `S a b c ⟶ a c (b c)` and both congruences. The
redex head is the constant `S`, so holes are never inspected. -/
inductive CStep : Ctx → Ctx → Prop
  | S_red (a b c : Ctx) : CStep (app (app (app S a) b) c) (app (app a c) (app b c))
  | appL {f f' x : Ctx} : CStep f f' → CStep (app f x) (app f' x)
  | appR {f x x' : Ctx} : CStep x x' → CStep (app f x) (app f x')

/-- Zero or more marked steps. -/
inductive CSteps : Ctx → Ctx → Prop
  | refl (C : Ctx) : CSteps C C
  | tail {C D E : Ctx} : CStep C D → CSteps D E → CSteps C E

theorem CSteps.single {C D : Ctx} (h : CStep C D) : CSteps C D := .tail h (.refl D)

theorem CSteps.trans {C D E : Ctx} (h₁ : CSteps C D) (h₂ : CSteps D E) : CSteps C E := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem CSteps.congL {f f' x : Ctx} (h : CSteps f f') : CSteps (app f x) (app f' x) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appL s) ih

theorem CSteps.congR {f x x' : Ctx} (h : CSteps x x') : CSteps (app f x) (app f x') := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appR s) ih

theorem CSteps.congApp {f f' x x' : Ctx} (h₁ : CSteps f f') (h₂ : CSteps x x') :
    CSteps (app f x) (app f' x') :=
  (CSteps.congL h₁).trans (CSteps.congR h₂)

/-- **A marked step survives every filling** (no K-freeness: the redex head is `S`, holes are only copied). -/
theorem CStep.fill {C D : Ctx} (h : CStep C D) (t : Term) : _root_.fill C t ⟶ _root_.fill D t := by
  induction h with
  | S_red a b c => exact Step.S_red _ _ _
  | appL _ ih => exact Step.appL ih
  | appR _ ih => exact Step.appR ih

/-- **Marked reductions survive every filling.** -/
theorem CSteps.fill {C D : Ctx} (h : CSteps C D) (t : Term) : _root_.fill C t ⟶* _root_.fill D t := by
  induction h with
  | refl => exact Steps.refl _
  | tail s _ ih => exact Steps.tail (s.fill t) ih

-- ## Certified contexts

/-- **Certified**: `C` reduces by marked steps to a context in which every hole is applied. -/
def Certified (C : Ctx) : Prop := ∃ C', CSteps C C' ∧ AppliedHoles C'

/-- **Certified contexts join the twins**: lift both marked reductions, then `twin_fill_joinable`. -/
theorem twin_certified_joinable {C : Ctx} (h : Certified C) :
    Joinable (fill C twin₁) (fill C twin₂) := by
  obtain ⟨C', hs, ha⟩ := h
  obtain ⟨w, h₁, h₂⟩ := twin_fill_joinable C' ha
  exact ⟨w, (hs.fill twin₁).trans h₁, (hs.fill twin₂).trans h₂⟩

-- ## Latent contexts

namespace Latent

/-- May a hole be the next argument of the partial spine `f`, with `k` arguments still to come? Yes
when it is the 1st argument of `S` and the spine reaches `n ≥ 3` (`k ≥ 2`), or the 2nd (`k ≥ 1`). -/
def slotOK : Nat → Ctx → Bool
  | k, .S => decide (2 ≤ k)
  | k, .app .S _ => decide (1 ≤ k)
  | _, _ => false

end Latent

open Latent

/-- **`LatentAt k C`**: `C`, read as a partial spine that will receive `k` more arguments, is latent —
a hole is at the head with `k ≥ 1` (applied), in an allowed slot of an S-spine (`slotOK`), or nowhere
else; every other argument is a non-hole latent term on its own. -/
inductive LatentAt : Nat → Ctx → Prop
  | hole {k : Nat} : LatentAt (k + 1) .hole
  | S {k : Nat} : LatentAt k .S
  | appHole {k : Nat} {f : Ctx} : LatentAt (k + 1) f → slotOK k f = true → LatentAt k (.app f .hole)
  | app {k : Nat} {f x : Ctx} : LatentAt (k + 1) f → x ≠ .hole → LatentAt 0 x → LatentAt k (.app f x)

/-- **Latent**: every hole is applied or is the 1st/2nd argument of an S-spine with at least 3 arguments. -/
def Latent (C : Ctx) : Prop := LatentAt 0 C

/-- The Boolean `LatentAt`. -/
def latentAt : Nat → Ctx → Bool
  | k, .hole => decide (1 ≤ k)
  | _, .S => true
  | k, .app f .hole => latentAt (k + 1) f && slotOK k f
  | k, .app f x => latentAt (k + 1) f && latentAt 0 x

/-- The Boolean `Latent`. -/
def latent (C : Ctx) : Bool := latentAt 0 C

theorem latentAt_iff : ∀ (C : Ctx) (k : Nat), latentAt k C = true ↔ LatentAt k C
  | .hole, k => by
    constructor
    · intro h
      cases k with
      | zero => simp [latentAt] at h
      | succ k => exact .hole
    · intro h; cases h; simp [latentAt]
  | .S, k => ⟨fun _ => .S, fun _ => rfl⟩
  | .app f .hole, k => by
    have ihf := latentAt_iff f (k + 1)
    constructor
    · intro h
      simp only [latentAt, Bool.and_eq_true] at h
      exact .appHole (ihf.1 h.1) h.2
    · intro h
      cases h with
      | appHole hf hs => simp only [latentAt, Bool.and_eq_true]; exact ⟨ihf.2 hf, hs⟩
      | app _ hx _ => exact absurd rfl hx
  | .app f .S, k => by
    have ihf := latentAt_iff f (k + 1)
    constructor
    · intro h
      simp only [latentAt, Bool.and_eq_true] at h
      exact .app (ihf.1 h.1) (by simp) .S
    · intro h
      cases h with
      | app hf _ _ => simp only [latentAt, Bool.and_eq_true]; exact ⟨ihf.2 hf, trivial⟩
  | .app f (.app x₁ x₂), k => by
    have ihf := latentAt_iff f (k + 1)
    have ihx := latentAt_iff (.app x₁ x₂) 0
    constructor
    · intro h
      simp only [latentAt, Bool.and_eq_true] at h
      exact .app (ihf.1 h.1) (by simp) (ihx.1 h.2)
    · intro h
      cases h with
      | app hf _ hx => simp only [latentAt, Bool.and_eq_true]; exact ⟨ihf.2 hf, ihx.2 hx⟩

/-- **`latent` decides `Latent`.** -/
theorem latent_iff (C : Ctx) : latent C = true ↔ Latent C := latentAt_iff C 0

example : latent (app (app (app S hole) S) S) = true := by decide
example : latent (app (app (app S S) hole) S) = true := by decide
example : latent (app (app (app S S) S) hole) = false := by decide
example : latent (app (app S hole) S) = false := by decide
example : latent hole = false := by decide
example : latent (app hole S) = true := by decide
example : latent (app S (app hole hole)) = false := by decide
example : latent (app (app (app (app S hole) S) S) S) = true := by decide

-- ## Latent contexts are certified

namespace Latent

/-- `spine C [a₁, …, aₙ] = C a₁ ⋯ aₙ`. -/
def spine : Ctx → List Ctx → Ctx
  | C, [] => C
  | C, a :: as => spine (app C a) as

/-- Marked reductions pass through a spine head. -/
theorem spine_congL {C C' : Ctx} (args : List Ctx) (h : CSteps C C') :
    CSteps (spine C args) (spine C' args) := by
  induction args generalizing C C' with
  | nil => exact h
  | cons a as ih => exact ih (CSteps.congL h)

/-- An application is applied-hole when its function is a hole or applied-hole and its argument is. -/
theorem ah_app {C a : Ctx} (hC : C = .hole ∨ AppliedHoles C) (ha : AppliedHoles a) :
    AppliedHoles (app C a) := by
  cases C with
  | hole => exact ha
  | S => exact ⟨trivial, ha⟩
  | app f g =>
    rcases hC with hC | hC
    · cases hC
    · exact ⟨hC, ha⟩

/-- An applied-hole head with applied-hole arguments gives an applied-hole spine. -/
theorem ah_spine {C : Ctx} {args : List Ctx} (hC : AppliedHoles C) (ha : ∀ a ∈ args, AppliedHoles a) :
    AppliedHoles (spine C args) := by
  induction args generalizing C with
  | nil => exact hC
  | cons a as ih =>
    exact ih (ah_app (Or.inr hC) (ha a (List.mem_cons_self ..)))
      (fun b hb => ha b (List.mem_cons_of_mem a hb))

/-- The argument case: certify `x` first, then pass it to `f` as one more (certified) pending argument. -/
theorem arg_case {f x : Ctx} {k : Nat} {args : List Ctx}
    (hf : ∀ args' : List Ctx, args'.length = k + 1 → (∀ a ∈ args', AppliedHoles a) →
      Certified (spine f args'))
    (hx : Certified x) (hl : args.length = k) (ha : ∀ a ∈ args, AppliedHoles a) :
    Certified (spine (app f x) args) := by
  obtain ⟨x', hxs, hxa⟩ := hx
  obtain ⟨D, hD, hDa⟩ := hf (x' :: args) (by simp [hl]) (by
    intro a ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact hxa
    · exact ha a ha')
  exact ⟨D, (spine_congL args (CSteps.congR hxs)).trans hD, hDa⟩

/-- Split a list of length `k + 1`. -/
theorem cons_of_length {args : List Ctx} {k : Nat} (hl : args.length = k + 1) :
    ∃ a as, args = a :: as ∧ as.length = k := by
  cases args with
  | nil => exact absurd hl.symm (Nat.succ_ne_zero k)
  | cons a as => exact ⟨a, as, rfl, Nat.succ.inj hl⟩

/-- **The latent spine theorem**: a partial spine latent with `k` pending arguments, applied to `k`
certified (applied-hole) arguments, is certified. Structural recursion on `C`, innermost first. -/
theorem spine_certified : ∀ (C : Ctx) (k : Nat) (args : List Ctx), LatentAt k C → args.length = k →
    (∀ a ∈ args, AppliedHoles a) → Certified (spine C args)
  | .hole, _, args, h, hl, ha => by
    cases h with
    | hole =>
      obtain ⟨a, as, rfl, -⟩ := cons_of_length hl
      exact ⟨_, .refl _, ah_spine (C := app .hole a) (ha a (List.mem_cons_self ..))
        (fun b hb => ha b (List.mem_cons_of_mem a hb))⟩
  | .S, _, _, _, _, ha => ⟨_, .refl _, ah_spine (C := .S) trivial ha⟩
  | .app .S .hole, k, args, h, hl, ha => by
    cases h with
    | app _ hx _ => exact absurd rfl hx
    | appHole _ hs =>
      -- `S □ a b ⟶ □ b (a b)`
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by simp [slotOK] at hs; omega⟩
      obtain ⟨a, as, rfl, hl₁⟩ := cons_of_length hl
      obtain ⟨b, rest, rfl, -⟩ := cons_of_length hl₁
      have hmem : ∀ c ∈ rest, c ∈ a :: b :: rest := fun c hc =>
        List.mem_cons_of_mem a (List.mem_cons_of_mem b hc)
      have hA := ha a (List.mem_cons_self ..)
      have hB := ha b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      exact ⟨spine (app (app .hole b) (app a b)) rest,
        spine_congL rest (CSteps.single (CStep.S_red _ _ _)),
        ah_spine (ah_app (Or.inr (ah_app (Or.inl rfl) hB)) (ah_app (Or.inr hA) hB))
          (fun c hc => ha c (hmem c hc))⟩
  | .app (.app .S y) .hole, k, args, h, hl, ha => by
    cases h with
    | app _ hx _ => exact absurd rfl hx
    | appHole hf hs =>
      -- `S y' □ b ⟶ y' b (□ b)`, with `y` certified to `y'` first (or `y = □`)
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp [slotOK] at hs; omega⟩
      obtain ⟨b, rest, rfl, -⟩ := cons_of_length hl
      have hB := ha b (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, AppliedHoles c := fun c hc => ha c (List.mem_cons_of_mem b hc)
      have hy : ∃ y', CSteps y y' ∧ (y' = .hole ∨ AppliedHoles y') := by
        cases hf with
        | appHole _ _ => exact ⟨.hole, .refl _, Or.inl rfl⟩
        | app _ _ hyL =>
          obtain ⟨y', hys, hya⟩ := spine_certified y 0 [] hyL rfl (by simp)
          exact ⟨y', hys, Or.inr hya⟩
      obtain ⟨y', hys, hya⟩ := hy
      exact ⟨spine (app (app y' b) (app .hole b)) rest,
        (spine_congL (b :: rest) (CSteps.congL (CSteps.congR hys))).trans
          (spine_congL rest (CSteps.single (CStep.S_red _ _ _))),
        ah_spine (ah_app (Or.inr (ah_app hya hB)) (ah_app (Or.inl rfl) hB)) hrest⟩
  | .app .hole .hole, k, _, h, _, _ => by
    cases h with
    | app _ hx _ => exact absurd rfl hx
    | appHole _ hs => simp [slotOK] at hs
  | .app (.app .hole _) .hole, k, _, h, _, _ => by
    cases h with
    | app _ hx _ => exact absurd rfl hx
    | appHole _ hs => simp [slotOK] at hs
  | .app (.app (.app _ _) _) .hole, k, _, h, _, _ => by
    cases h with
    | app _ hx _ => exact absurd rfl hx
    | appHole _ hs => simp [slotOK] at hs
  | .app f .S, k, args, h, hl, ha => by
    cases h with
    | app hf _ _ =>
      exact arg_case (fun args' hl' ha' => spine_certified f (k + 1) args' hf hl' ha')
        ⟨.S, .refl _, trivial⟩ hl ha
  | .app f (.app x₁ x₂), k, args, h, hl, ha => by
    cases h with
    | app hf _ hxL =>
      exact arg_case (fun args' hl' ha' => spine_certified f (k + 1) args' hf hl' ha')
        (spine_certified (.app x₁ x₂) 0 [] hxL rfl (by simp)) hl ha

end Latent

/-- **Latent contexts are certified**: every latent marked term reduces by marked S steps to a context
in which every hole is applied. -/
theorem latent_certified {C : Ctx} (h : Latent C) : Certified C :=
  Latent.spine_certified C 0 [] h rfl (by simp)

/-- **Latent contexts join the twins.** -/
theorem twin_latent_joinable {C : Ctx} (h : Latent C) : Joinable (fill C twin₁) (fill C twin₂) :=
  twin_certified_joinable (latent_certified h)

/-- Review Focus 5: `S □ S (S S (S □ S S))` — the copied third argument holds an inner latent redex,
certified before it is copied. -/
example : latent (app (app (app S hole) S) (app (app S S) (app (app (app S hole) S) S))) = true := by decide

example : Certified (app (app (app S hole) S) (app (app S S) (app (app (app S hole) S) S))) :=
  latent_certified ((latent_iff _).1 (by decide))

