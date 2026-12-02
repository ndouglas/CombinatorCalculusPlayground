--! # Stage 431: head normalisation — an infinite head sequence proves head divergence
-- `NoHnf E` quantifies over EVERY reduct of `E`, so until now the only way to show a concrete
-- term head-divergent was to know all its reducts. This file reduces that to the head sequence
-- alone, for K-free terms: if some reduction path reaches spine length ≤ 2, then the HEAD
-- sequence already does (`headSteps_of_hnf`, the head-normalisation theorem of combinatory
-- logic). Contrapositively, a K-free term whose head sequence keeps spine length ≥ 3 forever is
-- `NoHnf` (`NoHnf.of_headSeq`), and an invariant that is preserved by the (deterministic) head
-- step and forces spine length ≥ 3 is enough (`NoHnf.of_headInvariant`).
--
-- Every K-free step is THE head step or an argument step (`Step.head_or_arg`), and argument
-- steps keep the spine length. They do NOT commute with a following head step one at a time:
-- a step inside `f` of `S f g x` becomes, after the head step, a step at the HEAD of `f x (g x)`
-- (the `example` below). The proof therefore follows Takahashi's parallel-reduction route:
-- a parallel step `Par` (from `Confluence.lean`) out of a K-free term factors as head steps
-- followed by an internal parallel step `ParI` (`Par.headSteps_parI`), an internal parallel
-- step followed by a head step can be swapped (`ParI.headStep`), and `ParI` keeps the spine
-- length.
import CombinatorCalculusPlayground.Universality.ItemGrowth

open Term

/-- One argument step: a `Step` inside one of the spine arguments. -/
inductive ArgStep : Term → Term → Prop
  | here {t a a' : Term} : a ⟶ a' → ArgStep (app t a) (app t a')
  | left {t t' a : Term} : ArgStep t t' → ArgStep (app t a) (app t' a)

inductive ArgSteps : Term → Term → Prop
  | refl (t : Term) : ArgSteps t t
  | tail {t u v : Term} : ArgStep t u → ArgSteps u v → ArgSteps t v

theorem ArgStep.spineLength {t t' : Term} (h : ArgStep t t') :
    spineLength t' = spineLength t := by
  induction h with
  | here _ => rfl
  | left _ ih => simp [_root_.spineLength, ih]

theorem ArgSteps.spineLength {t t' : Term} (h : ArgSteps t t') :
    spineLength t' = spineLength t := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, s.spineLength]

/-- A K-free step is either the head step or an argument step. -/
theorem Step.head_or_arg {t t' : Term} (hK : KFree t) (h : t ⟶ t') :
    HeadStep t t' ∨ ArgStep t t' := by
  induction h with
  | K_red x y =>
    have hK' : KFree (app (app K x) y) := hK
    cases hK' with | app hl _ => cases hl with | app hk _ => cases hk
  | S_red f g x => exact Or.inl (HeadStep.root f g x)
  | appL _ ih =>
    cases hK with
    | app hl _ =>
      rcases ih hl with h | h
      · exact Or.inl (HeadStep.arg _ h)
      · exact Or.inr (ArgStep.left h)
  | appR s _ => exact Or.inr (ArgStep.here s)

/-- `S f g` (spine length two) has no head step. -/
private theorem HeadStep.not_spine2 {f g u : Term} (h : HeadStep (app (app S f) g) u) : False := by
  cases h with | arg _ h => cases h with | arg _ h => cases h

/-- The head step is deterministic. -/
theorem HeadStep.det {t u v : Term} (h1 : HeadStep t u) (h2 : HeadStep t v) : u = v := by
  induction h1 generalizing v with
  | root f g x =>
    cases h2 with
    | root => rfl
    | arg _ h => exact (HeadStep.not_spine2 h).elim
  | arg a h ih =>
    cases h2 with
    | root => exact (HeadStep.not_spine2 h).elim
    | arg _ h' => rw [ih h']

/-- Argument steps do not commute one at a time with a head step: in `S (S S S S) S S`, the
argument step `S S S S ⟶ S S (S S)` becomes a head step after the head step fires, and
`ArgSteps` cannot change the spine length (6 versus 4). -/
example : ¬ ∀ {t t' u' : Term}, ArgStep t t' → HeadStep t' u' →
    ∃ u, HeadStep t u ∧ ArgSteps u u' := by
  intro H
  have hs : app (app (app S S) S) S ⟶ app (app S S) (app S S) := Step.S_red S S S
  obtain ⟨u, hu, hu'⟩ := H (ArgStep.left (ArgStep.left (ArgStep.here (t := S) hs)))
    (HeadStep.root _ S S)
  rw [HeadStep.det hu (HeadStep.root _ S S)] at hu'
  have := hu'.spineLength
  simp [_root_.spineLength] at this

/-! ## Internal parallel reduction (Takahashi) -/

/-- Internal parallel reduction: the head atom stays, every spine argument reduces in parallel
(`Par` is the parallel reduction of `Confluence.lean`). -/
inductive ParI : Term → Term → Prop
  | S : ParI S S
  | K : ParI K K
  | app {t t' u u' : Term} : ParI t t' → Par u u' → ParI (app t u) (app t' u')

theorem ParI.spineLength {t t' : Term} (h : ParI t t') : spineLength t' = spineLength t := by
  induction h with
  | S => rfl
  | K => rfl
  | app _ _ ih => simp [_root_.spineLength, ih]

/-- Takahashi's main lemma: a parallel step out of a K-free term factors as head steps, then an
internal parallel step. -/
theorem Par.headSteps_parI {t t' : Term} (h : Par t t') (hK : KFree t) :
    ∃ m, HeadSteps t m ∧ ParI m t' := by
  induction h with
  | S => exact ⟨_, HeadSteps.refl _, ParI.S⟩
  | K => exact ⟨_, HeadSteps.refl _, ParI.K⟩
  | app _ hu iht _ =>
    cases hK with
    | app hl _ =>
      obtain ⟨m, hm, hi⟩ := iht hl
      exact ⟨_, hm.congArg _, ParI.app hi hu⟩
  | K_red y _ _ =>
    have hK' : KFree (Term.app (Term.app Term.K _) y) := hK
    cases hK' with | app hl _ => cases hl with | app hk _ => cases hk
  | S_red _ hg hx ihf _ _ =>
    have hK' : KFree (Term.app (Term.app (Term.app Term.S _) _) _) := hK
    cases hK' with
    | app hl _ => cases hl with
      | app hl _ => cases hl with
        | app _ hf =>
          obtain ⟨m, hm, hi⟩ := ihf hf
          exact ⟨_, HeadSteps.tail (HeadStep.root _ _ _) ((hm.congArg _).congArg _),
            ParI.app (ParI.app hi hx) (Par.app hg hx)⟩

/-- An internal parallel step followed by a head step: fire the head step first. -/
theorem ParI.headStep {n p : Term} (h : HeadStep n p) :
    ∀ {m : Term}, ParI m n → ∃ q, HeadStep m q ∧ Par q p := by
  induction h with
  | root f g x =>
    intro m hm
    cases hm with
    | app h3 hx => cases h3 with
      | app h2 hg => cases h2 with
        | app h1 hf => cases h1 with
          | S => exact ⟨_, HeadStep.root _ _ _, Par.app (Par.app hf hx) (Par.app hg hx)⟩
  | arg a _ ih =>
    intro m hm
    cases hm with
    | app hn ha =>
      obtain ⟨q, hq, hp⟩ := ih hn
      exact ⟨_, HeadStep.arg _ hq, Par.app hp ha⟩

/-- Head steps reaching spine length ≤ 2 lift back across an internal parallel step. -/
private theorem ParI.headSteps_hnf {y y' : Term} (h : HeadSteps y y')
    (hy' : _root_.spineLength y' ≤ 2) :
    ∀ {x : Term}, KFree x → ParI x y → ∃ x', HeadSteps x x' ∧ _root_.spineLength x' ≤ 2 := by
  induction h with
  | refl =>
    intro x _ hx
    exact ⟨x, HeadSteps.refl x, by rw [← hx.spineLength]; exact hy'⟩
  | tail s _ ih =>
    intro x hK hx
    obtain ⟨q, hq, hp⟩ := ParI.headStep s hx
    have hKq := hK.of_step hq.step
    obtain ⟨m, hm, hi⟩ := hp.headSteps_parI hKq
    obtain ⟨x', hx', hs⟩ := ih hy' (hKq.of_steps hm.steps) hi
    exact ⟨x', HeadSteps.tail hq (hm.trans hx'), hs⟩

/-! ## Head normalisation -/

/-- **Head normalisation.** If a K-free term reaches spine length ≤ 2 by any path, its head
sequence reaches spine length ≤ 2. -/
theorem headSteps_of_hnf {t w : Term} (hK : KFree t) (h : t ⟶* w) (hw : spineLength w ≤ 2) :
    ∃ w', HeadSteps t w' ∧ spineLength w' ≤ 2 := by
  induction h with
  | refl => exact ⟨_, HeadSteps.refl _, hw⟩
  | tail s _ ih =>
    obtain ⟨u', hu', hs⟩ := ih (hK.of_step s) hw
    obtain ⟨m, hm, hi⟩ := (Par.of_step s).headSteps_parI hK
    obtain ⟨x', hx', hs'⟩ := ParI.headSteps_hnf hu' hs (hK.of_steps hm.steps) hi
    exact ⟨x', hm.trans hx', hs'⟩

/-- A K-free term whose head sequence never drops below spine length 3 is head-divergent. -/
theorem NoHnf.of_headSeq {t : Term} (hK : KFree t) (h : ∀ w, HeadSteps t w → 3 ≤ spineLength w) :
    NoHnf t := by
  intro w hw
  rcases Nat.lt_or_ge (spineLength w) 3 with hlt | hge
  · obtain ⟨w', hw', hs⟩ := headSteps_of_hnf hK hw (by omega)
    have := h w' hw'
    omega
  · exact hge

/-- An invariant forcing spine length ≥ 3 and carried along by the head step proves `NoHnf`. -/
theorem NoHnf.of_headInvariant {t : Term} (hK : KFree t) (P : Term → Prop)
    (h3 : ∀ s, P s → 3 ≤ spineLength s) (hnext : ∀ s, P s → ∃ s', HeadStep s s' ∧ P s')
    (ht : P t) : NoHnf t := by
  have hP : ∀ {s w : Term}, HeadSteps s w → P s → P w := by
    intro s w hsw
    induction hsw with
    | refl => exact id
    | tail st _ ih =>
      intro hs
      obtain ⟨s', hs', hPs'⟩ := hnext _ hs
      rw [HeadStep.det st hs'] at ih
      exact ih hPs'
  exact NoHnf.of_headSeq hK fun w hw => h3 w (hP hw ht)
