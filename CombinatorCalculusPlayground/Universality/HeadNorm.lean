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
--
-- The file also proves that hnf arity (with convertible arguments) and head divergence are
-- invariants of `Joinable` (`hnf2_of_joinable`, `NoHnf.of_joinable`,
-- `not_joinable_of_noHnf_hnf2`), `NoHnf.of_headSteps_to`, head divergence by a head cycle
-- (`NoHnf.of_headCycle`), and the hnf1 separations `not_joinable_of_noHnf_hnf1` and
-- `not_joinable_hnf1_hnf2`.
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
`ArgSteps` cannot change the spine length (5 versus 4). -/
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

/-! ## Conversion invariants: hnf arity and head divergence -/

/-- `S` has no step. -/
private theorem Step.not_S {v : Term} (h : S ⟶ v) : False := by
  cases h

/-- A step out of `S a` is a step inside `a` (`S a` is not a redex). -/
private theorem Step.app_S {a v : Term} (h : app S a ⟶ v) : ∃ a', v = app S a' ∧ (a ⟶ a') := by
  cases h with
  | appL s => exact (Step.not_S s).elim
  | appR s => exact ⟨_, rfl, s⟩

/-- A step out of `S a b` is a step inside `a` or inside `b` (`S a b` is not a redex). -/
private theorem Step.app_app_S {a b v : Term} (h : app (app S a) b ⟶ v) :
    ∃ a' b', v = app (app S a') b' ∧ (a ⟶* a') ∧ (b ⟶* b') := by
  cases h with
  | appL s =>
    obtain ⟨a', rfl, sa⟩ := Step.app_S s
    exact ⟨a', b, rfl, Steps.tail sa (Steps.refl _), Steps.refl _⟩
  | appR s => exact ⟨a, _, rfl, Steps.refl _, Steps.tail s (Steps.refl _)⟩

/-- Reducts of `S` are `S`. -/
private theorem Steps.S_shape {v : Term} (h : S ⟶* v) : v = S := by
  cases h with
  | refl => rfl
  | tail s _ => exact (Step.not_S s).elim

/-- Reducts of `S a` are `S a'` with `a ⟶* a'`. -/
theorem Steps.app_S_shape {a v : Term} (h : app S a ⟶* v) :
    ∃ a', v = app S a' ∧ (a ⟶* a') := by
  generalize hx : app S a = x at h
  induction h generalizing a with
  | refl => exact ⟨a, hx.symm, Steps.refl _⟩
  | tail s _ ih =>
    subst hx
    obtain ⟨a₁, rfl, s₁⟩ := Step.app_S s
    obtain ⟨a', rfl, h'⟩ := ih rfl
    exact ⟨a', rfl, Steps.tail s₁ h'⟩

/-- Reducts of `S a b` are `S a' b'` with `a ⟶* a'` and `b ⟶* b'`: a spine-two `S` head stays
put, and reduction only happens inside the two arguments. -/
theorem Steps.hnf2_shape {a b v : Term} (h : app (app S a) b ⟶* v) :
    ∃ a' b', v = app (app S a') b' ∧ (a ⟶* a') ∧ (b ⟶* b') := by
  generalize hx : app (app S a) b = x at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, hx.symm, Steps.refl _, Steps.refl _⟩
  | tail s _ ih =>
    subst hx
    obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := Step.app_app_S s
    obtain ⟨a', b', rfl, ha', hb'⟩ := ih rfl
    exact ⟨a', b', rfl, ha₁.trans ha', hb₁.trans hb'⟩

/-- A K-free term of spine length ≤ 2 only reduces to terms of spine length ≤ 2. (Not true with
`K`: `K a b` has spine two and reduces to `a`.) -/
theorem Steps.spine_le_two {u v : Term} (hK : KFree u) (h : u ⟶* v) (hu : spineLength u ≤ 2) :
    spineLength v ≤ 2 := by
  match u, hK, h, hu with
  | .S, _, h, _ => rw [Steps.S_shape h]; simp [_root_.spineLength]
  | .app .S _, _, h, _ =>
    obtain ⟨a', rfl, _⟩ := Steps.app_S_shape h
    simp [_root_.spineLength]
  | .app (.app .S _) _, _, h, _ =>
    obtain ⟨a', b', rfl, _, _⟩ := Steps.hnf2_shape h
    simp [_root_.spineLength]
  | .app (.app (.app _ _) _) _, _, _, hu => simp [_root_.spineLength] at hu
  | .app .K _, .app hk _, _, _ => cases hk
  | .app (.app .K _) _, .app (.app hk _) _, _, _ => cases hk

/-- **Hnf arity is a conversion invariant.** If `t` reduces to `S a b` and `u` is convertible
with `t`, then `u` reduces to some `S a' b'` with `a' ≅ a` and `b' ≅ b`. -/
theorem hnf2_of_joinable {t u a b : Term} (h : Joinable t u) (ht : t ⟶* app (app S a) b) :
    ∃ a' b', (u ⟶* app (app S a') b') ∧ Joinable a a' ∧ Joinable b b' := by
  obtain ⟨w, htw, huw⟩ := h
  obtain ⟨z, hz, hwz⟩ := confluence ht htw
  obtain ⟨a', b', rfl, ha, hb⟩ := Steps.hnf2_shape hz
  exact ⟨a', b', huw.trans hwz, ⟨a', ha, Steps.refl _⟩, ⟨b', hb, Steps.refl _⟩⟩

/-- **Head divergence is a conversion invariant** (for a K-free partner): a reduct of `u` with
spine length ≤ 2 would, joined with the common reduct, give a reduct of `t` with spine ≤ 2. -/
theorem NoHnf.of_joinable {t u : Term} (hK : KFree u) (ht : NoHnf t) (h : Joinable t u) :
    NoHnf u := by
  obtain ⟨w, htw, huw⟩ := h
  intro u' hu'
  obtain ⟨z, hz, hwz⟩ := confluence hu' huw
  rcases Nat.lt_or_ge (spineLength u') 3 with hlt | hge
  · have := Steps.spine_le_two (hK.of_steps hu') hz (by omega)
    have := ht z (htw.trans hwz)
    omega
  · exact hge

/-- A head-divergent term is not convertible with a K-free term reducing to an `S a b`. -/
theorem not_joinable_of_noHnf_hnf2 {t u a b : Term} (hK : KFree u) (ht : NoHnf t)
    (hu : u ⟶* app (app S a) b) : ¬ Joinable t u := by
  intro h
  have := ((NoHnf.of_joinable hK ht h).of_steps hu).self
  simp [_root_.spineLength] at this

/-! ## Reaching a head-divergent term along the head sequence -/

/-- A term with a head step has its head `S` under at least three arguments. -/
theorem HeadStep.spine_ge_three {t u : Term} (h : HeadStep t u) : 3 ≤ spineLength t := by
  induction h with
  | root => simp [_root_.spineLength]
  | arg _ _ ih => simp only [_root_.spineLength]; omega

/-- Two head sequences out of the same term are comparable (the head step is deterministic). -/
theorem HeadSteps.comparable {t u : Term} (h : HeadSteps t u) :
    ∀ {w : Term}, HeadSteps t w → HeadSteps u w ∨ HeadSteps w u := by
  induction h with
  | refl => intro w hw; exact Or.inl hw
  | tail s rest ih =>
    intro w hw
    cases hw with
    | refl => exact Or.inr (HeadSteps.tail s rest)
    | tail s' rest' =>
      rw [HeadStep.det s s'] at ih
      exact ih rest'

/-- **A K-free term whose head sequence reaches a head-divergent term is head-divergent**: every
head reduct `w` either lies past the target (then it is a reduct of a `NoHnf` term) or on the way
to it (then it still has a head step, so spine length ≥ 3). -/
theorem NoHnf.of_headSteps_to {t u : Term} (hK : KFree t) (h : HeadSteps t u) (hu : NoHnf u) :
    NoHnf t := by
  refine NoHnf.of_headSeq hK fun w hw => ?_
  rcases h.comparable hw with huw | hwu
  · exact hu w huw.steps
  · cases hwu with
    | refl => exact hu.self
    | tail s _ => exact s.spine_ge_three

/-! ## Head divergence by a head cycle; hnf arity one against divergence and arity two -/

/-- A K-free term all of whose head reducts lie on a head path between `P`-states is head-divergent:
every `P`-state takes at least one head step and reaches a `P`-state again. -/
theorem NoHnf.of_headCycle {t : Term} (hK : KFree t) (P : Term → Prop)
    (hnext : ∀ s, P s → ∃ s₁ s', HeadStep s s₁ ∧ HeadSteps s₁ s' ∧ P s') (ht : P t) : NoHnf t := by
  -- Having a `P`-state ahead on the head path survives each head step.
  have ahead : ∀ {u w : Term}, HeadSteps u w → (∃ s', P s' ∧ HeadSteps u s') →
      ∃ s', P s' ∧ HeadSteps w s' := by
    intro u w huw
    induction huw with
    | refl => exact id
    | tail st _ ih =>
      rintro ⟨s', hs', hus'⟩
      apply ih
      cases hus' with
      | refl =>
        obtain ⟨s₁, s'', h1, h1s'', hs''⟩ := hnext _ hs'
        exact ⟨s'', hs'', HeadStep.det h1 st ▸ h1s''⟩
      | tail st' rest => exact ⟨s', hs', HeadStep.det st' st ▸ rest⟩
  refine NoHnf.of_headSeq hK fun w hw => ?_
  obtain ⟨s', hs', hws'⟩ := ahead hw ⟨t, ht, HeadSteps.refl t⟩
  cases hws' with
  | refl =>
    obtain ⟨_, _, h1, _, _⟩ := hnext _ hs'
    exact h1.spine_ge_three
  | tail st _ => exact st.spine_ge_three

/-- A head-divergent term is not convertible with a K-free term reducing to an `S a`. -/
theorem not_joinable_of_noHnf_hnf1 {t u a : Term} (hK : KFree u) (ht : NoHnf t) (hu : u ⟶* app S a) :
    ¬ Joinable t u := by
  intro h
  have := ((NoHnf.of_joinable hK ht h).of_steps hu).self
  simp [_root_.spineLength] at this

/-- An `S a` is never convertible with an `S b c`: hnf arity is a conversion invariant. -/
theorem not_joinable_hnf1_hnf2 {a b c : Term} : ¬ Joinable (app S a) (app (app S b) c) := by
  intro h
  obtain ⟨a', b', hred, -, -⟩ := hnf2_of_joinable h.symm (Steps.refl _)
  obtain ⟨_, heq, -⟩ := Steps.app_S_shape hred
  cases heq
