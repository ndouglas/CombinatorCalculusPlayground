--! # Stage 413: the peeling lemma — permanent arguments under a head-divergent operator
-- RTA open problem #97 (the word problem for S) narrows, by confluence and Waldmann's
-- normalization theorem, to convertibility of non-normalizing S-terms. The working notes
-- (`docs/rta97-notes.md`) organise that core around the INFINITE LEFT SPINE: a term with
-- no head normal form has head-sequence spine lengths tending to infinity (Waldmann 1998,
-- top termination), so its bottom arguments become PERMANENT and the infinitary normal
-- form is an infinite spine of permanent items. The finite, machine-checkable kernel of
-- that picture is this file:
--
--   * `NoHnf E` — no reduct of `E` has spine length ≤ 2 (equivalently, E never reaches a
--     head normal form). Closed under reduction; such terms never normalize.
--   * `Steps.app_of_noHnf` — every reduct of `E c` with `NoHnf E` is `E' c'` with `E ⟶* E'`
--     and `c ⟶* c'`: the last argument is never consumed, because the only root redexes of
--     an application `E c` need `E` of spine length ≤ 2.
--   * `joinable_app_iff_of_noHnf` — PEELING: for `NoHnf E`, `NoHnf F`,
--     `Joinable (E c) (F d) ↔ Joinable E F ∧ Joinable c d`. One permanent item of the
--     infinite spine, compared exactly.
--
-- Iterating the peel along the head sequence is the necessity half of the notes' Theorem
-- (`t ~ u ⟹ INF t = INF u`) at every finite depth; the sufficiency half (C3) is the open
-- conjecture. Nothing here needs K-freeness: the lemmas hold for all `Term`s.
import CombinatorCalculusPlayground.Reachability

open Term

/-- A term with spine length ≥ 3 always has a redex (its head combinator is applied to at
least three arguments, and both `S` and `K` fire inside such a prefix). -/
theorem exists_step_of_spine : ∀ {t : Term}, 3 ≤ spineLength t → ∃ u, t ⟶ u := by
  intro t
  induction t with
  | S => intro h; simp [spineLength] at h
  | K => intro h; simp [spineLength] at h
  | app l r ih =>
    intro h
    simp only [spineLength] at h
    rcases Nat.lt_or_ge (spineLength l) 3 with hl | hl
    · -- spineLength l = 2: l = app (app h x) y with h an atom
      have hl2 : spineLength l = 2 := by omega
      match l, hl2 with
      | app (app h x) y, hl2 =>
        simp only [spineLength] at hl2
        have hh : spineLength h = 0 := by omega
        match h, hh with
        | Term.S, _ => exact ⟨_, Step.S_red x y r⟩
        | Term.K, _ => exact ⟨_, Step.appL (Step.K_red x y)⟩
    · obtain ⟨l', hl'⟩ := ih hl
      exact ⟨app l' r, Step.appL hl'⟩

/-- Normal forms have spine length at most 2. -/
theorem NormalForm.spineLength_le {t : Term} (h : NormalForm t) : spineLength t ≤ 2 := by
  rcases Nat.lt_or_ge 2 (spineLength t) with h3 | h3
  · exact absurd (exists_step_of_spine h3) h
  · exact h3

/-- `E` never reaches a head normal form: every reduct keeps spine length ≥ 3. -/
def NoHnf (E : Term) : Prop := ∀ E', (E ⟶* E') → 3 ≤ spineLength E'

theorem NoHnf.self {E : Term} (h : NoHnf E) : 3 ≤ spineLength E := h E (Steps.refl E)

theorem NoHnf.of_steps {E E' : Term} (h : NoHnf E) (hs : E ⟶* E') : NoHnf E' :=
  fun E'' h'' => h E'' (Steps.trans hs h'')

/-- A head-divergent term never normalizes (every reduct still has a redex). -/
theorem NoHnf.not_normalizes {E : Term} (h : NoHnf E) : ¬ ∃ n, (E ⟶* n) ∧ NormalForm n := by
  rintro ⟨n, hn, hnf⟩
  have := hnf.spineLength_le
  have := h n hn
  omega

/-- One step out of `E c` with `NoHnf E` stays an application `E' c'`: a root redex would
need `E` of spine length ≤ 2. -/
theorem Step.app_of_noHnf {E c v : Term} (hE : NoHnf E) (h : app E c ⟶ v) :
    ∃ E' c', v = app E' c' ∧ (E ⟶* E') ∧ (c ⟶* c') := by
  cases h with
  | S_red f g x =>
    -- E = app (app S f) g has spine length 2
    have := hE.self
    simp [spineLength] at this
  | K_red x y =>
    have := hE.self
    simp [spineLength] at this
  | appL s => exact ⟨_, c, rfl, Steps.single s, Steps.refl c⟩
  | appR s => exact ⟨E, _, rfl, Steps.refl E, Steps.single s⟩

-- The induction, stated with the operator and argument universally quantified so that the
-- inductive hypothesis can move them (the source term changes along the path).
private theorem app_of_noHnf_aux {t v : Term} (ht : t ⟶* v) :
    ∀ {E c : Term}, t = app E c → NoHnf E →
      ∃ E' c', v = app E' c' ∧ (E ⟶* E') ∧ (c ⟶* c') := by
  induction ht with
  | refl t => intro E c heq _; exact ⟨E, c, heq, Steps.refl E, Steps.refl c⟩
  | tail s _ ih =>
    intro E c heq hE
    subst heq
    obtain ⟨E1, c1, rfl, hE1, hc1⟩ := Step.app_of_noHnf hE s
    obtain ⟨E', c', rfl, hE', hc'⟩ := ih rfl (hE.of_steps hE1)
    exact ⟨E', c', rfl, Steps.trans hE1 hE', Steps.trans hc1 hc'⟩

/-- **Permanence.** Every reduct of `E c` with `NoHnf E` is `E' c'` with `E ⟶* E'`, `c ⟶* c'`. -/
theorem Steps.app_of_noHnf {E c v : Term} (hE : NoHnf E) (h : app E c ⟶* v) :
    ∃ E' c', v = app E' c' ∧ (E ⟶* E') ∧ (c ⟶* c') :=
  app_of_noHnf_aux h rfl hE

/-- **Peeling.** Under head-divergent operators, joinability of applications is joinability
of the parts. This is one permanent item of the infinite left spine, compared exactly. -/
theorem joinable_app_iff_of_noHnf {E F c d : Term} (hE : NoHnf E) (hF : NoHnf F) :
    Joinable (app E c) (app F d) ↔ Joinable E F ∧ Joinable c d := by
  constructor
  · rintro ⟨w, hw1, hw2⟩
    obtain ⟨E1, c1, rfl, hE1, hc1⟩ := Steps.app_of_noHnf hE hw1
    obtain ⟨E2, c2, heq, hE2, hc2⟩ := Steps.app_of_noHnf hF hw2
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨⟨E1, hE1, hE2⟩, ⟨c1, hc1, hc2⟩⟩
  · rintro ⟨⟨E', h1, h2⟩, ⟨c', h3, h4⟩⟩
    exact ⟨app E' c', Steps.congApp h1 h3, Steps.congApp h2 h4⟩

/-- The peel is stable under reduction of either side: head reducts of a head-divergent
term are head-divergent, so the lemma iterates along the head sequence. -/
theorem joinable_app_iff_of_noHnf' {E F c d E₀ F₀ : Term} (hE : NoHnf E) (hF : NoHnf F)
    (hE₀ : E₀ ⟶* E) (hF₀ : F₀ ⟶* F) :
    Joinable (app E₀ c) (app F₀ d) ↔ Joinable E F ∧ Joinable c d := by
  rw [← joinable_app_iff_of_noHnf hE hF]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    -- w is a common reduct of E₀ c and F₀ d; join it with E c and F d by confluence
    obtain ⟨w1, hw1a, hw1b⟩ := confluence (Steps.congL hE₀) hw1
    obtain ⟨w2, hw2a, hw2b⟩ := confluence (Steps.congL hF₀) hw2
    obtain ⟨w3, hw3a, hw3b⟩ := confluence hw1b hw2b
    exact ⟨w3, Steps.trans hw1a hw3a, Steps.trans hw2a hw3b⟩
  · rintro ⟨w, hw1, hw2⟩
    exact ⟨w, Steps.trans (Steps.congL hE₀) hw1, Steps.trans (Steps.congL hF₀) hw2⟩

-- The two 7-leaf divergent terms (C1(b)) are head-divergent? No — they have head normal
-- forms (Stage 413 data); head divergence first appears at 8 leaves. We record the shape
-- of the definition on a trivial instance only: a head normal form is never `NoHnf`.
example : ¬ NoHnf (app S S) := fun h => by have := h.self; simp [spineLength] at this
