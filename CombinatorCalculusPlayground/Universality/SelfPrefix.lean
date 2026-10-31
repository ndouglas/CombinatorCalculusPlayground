--! # Stage 416: self-prefixing, engine recurrence, and self-embedding
-- RTA #97, the C30 line (`docs/rta97-notes.md` §9). A λ-calculus-style counterexample to C30
-- (the Y/Θ mechanism) needs the descent of counterexamples to CYCLE at the engine level:
-- an engine `E_k` of the infinite left spine convertible with a later engine `E_j`. Since
-- `E_k ⟶* E_j c_j ⋯ c_{k+1}` (the later engine sits above the items produced in between),
-- such a cycle makes `E_j` SELF-PREFIXING: convertible with itself applied to a block of its
-- own permanent items. This file is the finite kernel of that reduction:
--
--   * `NoHnf.apps` — applying a head-divergent term to any arguments keeps it head-divergent.
--   * `Steps.apps_of_noHnf` — permanence for a block of arguments: every reduct of
--     `E a₁ ⋯ aₙ` with `NoHnf E` is `E' a₁' ⋯ aₙ'` (`Steps.app_of_noHnf` iterated).
--   * `selfPrefix_iff` — for `NoHnf X`: `X ~ X a⃗` iff `X` reduces to a term `X' a⃗'`
--     whose operator `X'` is itself a reduct of `X`.
--   * `engine_recurrence` — an engine convertible with a later engine is self-prefixing.
--   * `selfEmbed_of_selfPrefix` — a self-prefixing head-divergent term is SELF-EMBEDDING:
--     it reduces to a term containing a reduct of itself as a proper subterm.
--
-- The probes (`probes/stage416_selfembed.py`) find no self-embedding S-term through 13
-- leaves; the notes record what that does and does not imply. Nothing here needs
-- K-freeness or top termination; the lemmas hold for all `Term`s.
import CombinatorCalculusPlayground.Universality.InfSpine
import CombinatorCalculusPlayground.Conservation

open Term

/-- `apps t [a₁, …, aₙ] = t a₁ ⋯ aₙ`. -/
def apps : Term → List Term → Term
  | t, [] => t
  | t, a :: as => apps (app t a) as

@[simp] theorem apps_nil (t : Term) : apps t [] = t := rfl
@[simp] theorem apps_cons (t a : Term) (as : List Term) : apps t (a :: as) = apps (app t a) as := rfl

/-- Pointwise reduction of argument lists. -/
inductive StepsList : List Term → List Term → Prop
  | nil : StepsList [] []
  | cons {a b : Term} {as bs : List Term} : (a ⟶* b) → StepsList as bs → StepsList (a :: as) (b :: bs)

theorem StepsList.refl : ∀ as : List Term, StepsList as as
  | [] => StepsList.nil
  | a :: as => StepsList.cons (Steps.refl a) (StepsList.refl as)

theorem StepsList.length_eq {as bs : List Term} (h : StepsList as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Reduction is compatible with `apps`. -/
theorem Steps.congApps {t t' : Term} : ∀ {as bs : List Term},
    (t ⟶* t') → StepsList as bs → apps t as ⟶* apps t' bs := by
  intro as
  induction as generalizing t t' with
  | nil => intro bs h hl; cases hl; simpa using h
  | cons a as ih =>
    intro bs h hl
    cases hl with
    | cons ha hl' =>
      simp only [apps_cons]
      exact ih (Steps.congApp h ha) hl'

/-- A head-divergent operator applied to one more argument is still head-divergent. -/
theorem NoHnf.app {E : Term} (hE : NoHnf E) (a : Term) : NoHnf (app E a) := by
  intro v hv
  obtain ⟨E', a', rfl, hE', _⟩ := Steps.app_of_noHnf hE hv
  have := hE E' hE'
  simp only [spineLength]; omega

theorem NoHnf.apps {E : Term} (hE : NoHnf E) : ∀ as : List Term, NoHnf (apps E as) := by
  intro as
  induction as generalizing E with
  | nil => simpa using hE
  | cons a as ih => exact ih (hE.app a)

/-- **Block permanence.** Every reduct of `E a₁ ⋯ aₙ` with `NoHnf E` is `E' a₁' ⋯ aₙ'`
with `E ⟶* E'` and `aᵢ ⟶* aᵢ'`: none of the arguments is ever consumed. -/
theorem Steps.apps_of_noHnf {E : Term} : ∀ {as : List Term} {v : Term}, NoHnf E →
    (apps E as ⟶* v) → ∃ E' as', v = apps E' as' ∧ (E ⟶* E') ∧ StepsList as as' := by
  intro as
  induction as generalizing E with
  | nil =>
    intro v _ hv
    exact ⟨v, [], rfl, by simpa using hv, StepsList.refl []⟩
  | cons a as ih =>
    intro v hE hv
    obtain ⟨F', as', rfl, hF', has'⟩ := ih (hE.app a) hv
    obtain ⟨E', a', rfl, hE', ha'⟩ := Steps.app_of_noHnf hE hF'
    exact ⟨E', a' :: as', rfl, hE', StepsList.cons ha' has'⟩

/-- **Self-prefixing, characterised.** For a head-divergent `X`, `X ~ X a⃗` holds exactly when
some reduction of `X` ends in `X' a⃗'` whose operator `X'` is a reduct of `X` (and `a⃗ ⟶* a⃗'`).
Hence self-prefixing is a statement about the head sequence of `X` alone. -/
theorem selfPrefix_iff {X : Term} (hX : NoHnf X) (as : List Term) :
    Joinable X (apps X as) ↔
      ∃ X' as', (X ⟶* X') ∧ (X ⟶* apps X' as') ∧ StepsList as as' := by
  constructor
  · rintro ⟨w, hw1, hw2⟩
    obtain ⟨X', as', rfl, hX', has'⟩ := Steps.apps_of_noHnf hX hw2
    exact ⟨X', as', hX', hw1, has'⟩
  · rintro ⟨X', as', h1, h2, h3⟩
    exact ⟨apps X' as', h2, Steps.congApps h1 h3⟩

/-- **Engine recurrence forces self-prefixing.** If an engine `E` reduces to a later engine
`F` sitting above a block of items `cs` (`E ⟶* F c₁ ⋯ cₙ`), and the two engines are
convertible, then `F` is convertible with itself applied to that block. -/
theorem engine_recurrence {E F : Term} {cs : List Term} (h : E ⟶* apps F cs)
    (hEF : Joinable E F) : Joinable F (apps F cs) := by
  obtain ⟨w, hEw, hFw⟩ := hEF
  obtain ⟨w', hww', hcw'⟩ := confluence hEw h
  exact ⟨w', Steps.trans hFw hww', hcw'⟩

/-- `t` is a subterm of `apps t as`. -/
theorem Subterm.apps (t : Term) : ∀ as : List Term, Subterm t (apps t as) := by
  intro as
  induction as generalizing t with
  | nil => exact Subterm.refl t
  | cons a as ih => exact Subterm.trans (Subterm.appL t a) (ih (app t a))

/-- With a non-empty argument list the subterm is proper: `apps t (a :: as)` is strictly bigger. -/
theorem leafCount_lt_apps (t a : Term) : ∀ as : List Term, leafCount t < leafCount (apps t (a :: as)) := by
  intro as
  induction as generalizing t a with
  | nil =>
    simp only [apps_cons, apps_nil, leafCount]
    have := leafCount_pos a
    omega
  | cons b as ih =>
    have h1 := ih (app t a) b
    simp only [apps_cons] at h1 ⊢
    simp only [leafCount] at h1
    have := leafCount_pos a
    omega

/-- `t` self-embeds: some reduct of `t` contains, as a PROPER subterm, a term convertible with
`t`. (Probed through 13 leaves with bounded reduct sets — none found.) -/
def SelfEmbed (t : Term) : Prop :=
  ∃ v s, (t ⟶* v) ∧ Subterm s v ∧ s ≠ v ∧ Joinable t s

/-- A self-prefixing head-divergent term self-embeds. Contrapositive: if no S-term self-embeds,
no head-divergent term is convertible with itself applied to a non-empty block, and the
descent of counterexamples to C30 can never recur at the engine level. -/
theorem selfEmbed_of_selfPrefix {X : Term} (hX : NoHnf X) (a : Term) (as : List Term)
    (h : Joinable X (apps X (a :: as))) : SelfEmbed X := by
  obtain ⟨X', as', hX', hred, hl⟩ := (selfPrefix_iff hX (a :: as)).1 h
  cases as' with
  | nil => exact absurd hl.length_eq (by simp)
  | cons a' as' =>
    refine ⟨apps X' (a' :: as'), X', hred, Subterm.apps X' _, ?_, X', hX', Steps.refl X'⟩
    intro heq
    have := leafCount_lt_apps X' a' as'
    rw [← heq] at this
    exact Nat.lt_irrefl _ this

/-- **Fixed points of S-terms never normalize.** If `a b ~ b` and `b ⟶* n` with `n` normal, then
`a n ~ n`, so `a n ⟶* n`; but pure-S reduction never loses leaves and `a n` has more leaves than `n`.
(Notes §9: a fixed-point-like item relation in a periodic stream needs non-normalizing items.) -/
theorem fixedPoint_not_normalizing {a b n : Term} (hk : KFree (app a n))
    (hab : Joinable (app a b) b) (hbn : b ⟶* n) (hn : NormalForm n) : False := by
  obtain ⟨w, haw, hbw⟩ := hab
  -- app a b ⟶* n: join w with n, which is normal
  obtain ⟨v, hwv, hnv⟩ := confluence hbw hbn
  have hvn : v = n := hn.steps_eq hnv
  rw [hvn] at hwv
  have h1 : app a b ⟶* n := Steps.trans haw hwv
  have h2 : app a b ⟶* app a n := Steps.congR hbn
  -- app a n and n are joinable, hence app a n ⟶* n
  obtain ⟨u, hu1, hu2⟩ := confluence h2 h1
  have hun : u = n := hn.steps_eq hu2
  rw [hun] at hu1
  have := leafCount_le_of_steps hk hu1
  have := leafCount_pos a
  simp [leafCount] at *
  omega

-- ## Head reduction and the shape of a head normal form's first argument (Stage 416, Theorem A)

/-- One head step: fire the head redex `S f g x`, possibly under further arguments. -/
inductive HeadStep : Term → Term → Prop
  | root (f g x : Term) : HeadStep (app (app (app S f) g) x) (app (app f x) (app g x))
  | arg {t u : Term} (a : Term) : HeadStep t u → HeadStep (app t a) (app u a)

inductive HeadSteps : Term → Term → Prop
  | refl (t : Term) : HeadSteps t t
  | tail {t u v : Term} : HeadStep t u → HeadSteps u v → HeadSteps t v

theorem HeadStep.not_S {t : Term} (h : HeadStep t S) : False := by cases h
theorem HeadStep.not_K {t : Term} (h : HeadStep t K) : False := by cases h

/-- A head step never produces a term of spine length one with head `S`. -/
theorem HeadStep.not_app_S {t u : Term} (h : HeadStep t (app S u)) : False := by
  cases h with
  | arg a h' => exact h'.not_S

/-- **The first argument of a head normal form is born as a third argument.** If a head step
produces `S u v` (spine length two) then the step fired `S S y u`, so `v = y u`. -/
theorem HeadStep.hnf_shape {t u v : Term} (h : HeadStep t (app (app S u) v)) :
    ∃ y, v = app y u := by
  cases h with
  | root => exact ⟨_, rfl⟩
  | arg a h' => exact absurd h' HeadStep.not_app_S

/-- Along a head reduction to a two-argument head normal form `S u v`, either the start already
is that hnf or `v = y u` for some `y`: in the second case `|u| < |v|`. (Stage 416 Theorem A:
this is what bounds the operator chain of a constant normalizing stream.) -/
theorem HeadSteps.hnf_shape : ∀ {t w : Term}, HeadSteps t w → ∀ {u v : Term},
    w = app (app S u) v → t = w ∨ ∃ y, v = app y u := by
  intro t w h
  induction h with
  | refl t => intro u v _; exact Or.inl rfl
  | tail s _ ih =>
    intro u v hw
    rcases ih hw with h1 | hy
    · subst h1
      rw [hw] at s
      exact Or.inr (HeadStep.hnf_shape s)
    · exact Or.inr hy
