import CombinatorCalculusPlayground.Universality.HeadNorm
import CombinatorCalculusPlayground.Universality.ItemGrowth
import CombinatorCalculusPlayground.Universality.ADepth

/-!
# Stage 559: C95's hypothesis structure `AinfClass`, its closure facts, and two controls

Promoted from the Stage 556 (R85) prototype `probes/prototypes/stage556/lean/C95Obstr.lean` (reviewed, R85 review;
nit 5 — an unlabelled meta-claim in the docstring — fixed here). Report: `docs/rta97-r85-c95-2026-12-19.md`.
Stated over kernel terms (`Term`, `HeadStep`, `HeadSteps`, `KFree`, `HeadStep.det` from `HeadNorm.lean`).

* `AinfClass A` — R84 §2.3's Lean shape of C95's hypothesis: every member is K-free and head-reduces to `E c` with
  `E, c` members. C95 [conjecture] says every `AinfClass` is empty.
  **Satisfiability witness** `AinfClass.witness`: the empty predicate (C95 says it is the only one).
* `AinfClass.never` — **members are head-divergent**: no head reduct of a member is `S`, `S f` or `S f g` (R84
  Lemma A1, no-hnf part). Proof: lexicographic induction (number of head steps, then subterm), using determinism
  (`HeadStep.det`) and the lifting lemma `lift` (a term `E c` whose `E` never reaches `S f g` only reduces inside `E`).
* `AinfClass.reducts` — the head reducts of members form an `AinfClass` (R84 Lemma A2, first clause, R85 review n1's
  coinductive proof); `AinfClass.sup_app` — closure under application.
* `AinfClass.not_depthLE_zero` (Stage 559 bridge to `ADepth.DepthLE`): no member has a depth-0 certificate.
* **Control 1** (`tauClass_inhabited`, a separate structure `TauClass`): with one extra rule `τ ⟶ S τ τ τ` (τ modelled
  by the inert constant `K`, i.e. the rational infinite S-term τ = S τ τ τ), the same coinductive shape IS inhabited
  (by all K-only applicative terms). C95 is false for rational infinite S-terms: a proof must use the finiteness of
  terms (as C92's size descent does).
* **Control 2** (`bekw_cycle`): in the BEKW algebra (`HnfAut.d`), 34 · 34 = 34, so the gfp of X ↦ X ∩ X·X over the
  no-hnf states is {34} ≠ ∅. The consequence that a certificate using only an application-homomorphic,
  head-step-invariant finite abstraction cannot prove C95 is [paper] (R85 Proposition 11, for every finite
  abstraction); only the table fact is checked here.

All results [kernel]; axioms ⊆ [propext, Quot.sound] (pinned in `Audit.lean`).
-/

set_option autoImplicit false

namespace C95
open Term

/-- C95's coinductive hypothesis. -/
structure AinfClass (A : Term → Prop) : Prop where
  kfree : ∀ t, A t → KFree t
  unfold : ∀ t, A t → ∃ E c, HeadSteps t (app E c) ∧ A E ∧ A c

/-- **Satisfiability witness**: the empty predicate. -/
theorem AinfClass.witness : AinfClass (fun _ => False) := ⟨fun _ h => h.elim, fun _ h => h.elim⟩

-- ## Counted head sequences

inductive HSN : Nat → Term → Term → Prop
  | refl (t : Term) : HSN 0 t t
  | tail {n : Nat} {t u v : Term} : HeadStep t u → HSN n u v → HSN (n + 1) t v

theorem _root_.HeadSteps.toN {t u : Term} (h : HeadSteps t u) : ∃ n, HSN n t u := by
  induction h with
  | refl t => exact ⟨0, .refl t⟩
  | tail s _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .tail s hn⟩

theorem HSN.toSteps {n : Nat} {t u : Term} (h : HSN n t u) : HeadSteps t u := by
  induction h with
  | refl t => exact .refl t
  | tail s _ ih => exact .tail s ih

theorem HSN.zero_eq {t u : Term} (h : HSN 0 t u) : u = t := by
  cases h; rfl

/-- Determinism: two counted head sequences from the same term are comparable. -/
theorem HSN.cmp {n : Nat} {t u : Term} (h : HSN n t u) :
    ∀ {m : Nat} {w : Term}, HSN m t w → (m ≤ n ∧ HSN (n - m) w u) ∨ (n < m ∧ HSN (m - n) u w) := by
  induction h with
  | refl t =>
    intro m w hw
    cases hw with
    | refl => exact Or.inl ⟨Nat.le_refl 0, .refl _⟩
    | tail s r => exact Or.inr ⟨Nat.succ_pos _, by simpa using HSN.tail s r⟩
  | @tail n t u v s rest ih =>
    intro m w hw
    cases hw with
    | refl => exact Or.inl ⟨Nat.zero_le _, by simpa using HSN.tail s rest⟩
    | @tail m' _ u' _ s' rest' =>
      rw [HeadStep.det s s'] at ih
      rcases ih rest' with ⟨hle, h⟩ | ⟨hlt, h⟩
      · exact Or.inl ⟨Nat.succ_le_succ hle, by simpa [Nat.add_sub_add_right] using h⟩
      · exact Or.inr ⟨Nat.succ_lt_succ hlt, by simpa [Nat.add_sub_add_right] using h⟩

-- ## Head normal forms (spine ≤ 2 under S) are stuck

def Hnf2 (w : Term) : Prop := w = S ∨ (∃ f, w = app S f) ∨ (∃ f g, w = app (app S f) g)

theorem Hnf2.stuck {w u : Term} (hw : Hnf2 w) (h : HeadStep w u) : False := by
  rcases hw with rfl | ⟨f, rfl⟩ | ⟨f, g, rfl⟩
  · cases h
  · cases h with | arg _ h => cases h
  · cases h with | arg _ h => cases h with | arg _ h => cases h

theorem Hnf2.hsn {w u : Term} {n : Nat} (hw : Hnf2 w) (h : HSN n w u) : u = w := by
  cases h with
  | refl => rfl
  | tail s _ => exact (hw.stuck s).elim

theorem Hnf2.of_app {E c : Term} (h : Hnf2 (app E c)) : Hnf2 E := by
  rcases h with h | ⟨f, h⟩ | ⟨f, g, h⟩
  · cases h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr (Or.inl ⟨f, rfl⟩)

/-- **Lifting**: if `E` never reaches `S f g` within `n` steps, the `n`-step reduct of `E c` is `E' c`. -/
theorem lift : ∀ (n : Nat) {E c w : Term}, HSN n (app E c) w →
    (∀ j, j ≤ n → ∀ f g, ¬ HSN j E (app (app S f) g)) → ∃ j E', j ≤ n ∧ HSN j E E' ∧ w = app E' c := by
  intro n
  induction n with
  | zero => intro E c w h _; exact ⟨0, E, Nat.le_refl 0, .refl E, h.zero_eq⟩
  | succ n ih =>
    intro E c w h hE
    cases h with
    | tail s rest =>
      cases s with
      | root f g x => exact (hE 0 (Nat.zero_le _) f g (.refl _)).elim
      | arg _ s =>
        obtain ⟨j, E', hj, hj', rfl⟩ := ih rest fun j hj f g hh =>
          hE (j + 1) (Nat.succ_le_succ hj) f g (.tail s hh)
        exact ⟨j + 1, E', Nat.succ_le_succ hj, .tail s hj', rfl⟩

variable {A : Term → Prop}

theorem AinfClass.not_S (hA : AinfClass A) : ¬ A S := by
  intro h
  obtain ⟨E, c, hs, _, _⟩ := hA.unfold _ h
  obtain ⟨n, hn⟩ := hs.toN
  have := Hnf2.hsn (show Hnf2 S from Or.inl rfl) hn
  cases this

theorem AinfClass.not_S1 (hA : AinfClass A) (f : Term) : ¬ A (app S f) := by
  intro h
  obtain ⟨E, c, hs, hE, _⟩ := hA.unfold _ h
  obtain ⟨n, hn⟩ := hs.toN
  have := Hnf2.hsn (show Hnf2 (app S f) from Or.inr (Or.inl ⟨f, rfl⟩)) hn
  cases this
  exact hA.not_S hE

theorem AinfClass.not_hnf2 (hA : AinfClass A) {w : Term} (hw : Hnf2 w) : ¬ A w := by
  intro h
  rcases hw with rfl | ⟨f, rfl⟩ | ⟨f, g, rfl⟩
  · exact hA.not_S h
  · exact hA.not_S1 f h
  · obtain ⟨E, c, hs, hE, _⟩ := hA.unfold _ h
    obtain ⟨n, hn⟩ := hs.toN
    have := Hnf2.hsn (show Hnf2 (app (app S f) g) from Or.inr (Or.inr ⟨f, g, rfl⟩)) hn
    cases this
    exact hA.not_S1 f hE

/-- One stage of the lexicographic induction: the claim for `m` steps, given it for fewer steps. -/
theorem AinfClass.never_at (hA : AinfClass A) (m : Nat)
    (ih : ∀ m', m' < m → ∀ E, A E → ∀ w, HSN m' E w → ¬ Hnf2 w) :
    ∀ E, A E → ∀ w, HSN m E w → ¬ Hnf2 w := by
  intro E
  induction E with
  | S => intro h; exact (hA.not_S h).elim
  | K => intro h; exact absurd (hA.kfree _ h) (by intro hk; cases hk)
  | app E₀ c₀ ihE₀ _ =>
    intro hE w hw hH
    obtain ⟨E₁, c₁, hs, hA₁, _⟩ := hA.unfold _ hE
    obtain ⟨p, hp⟩ := hs.toN
    rcases hp.cmp hw with ⟨hle, h⟩ | ⟨hlt, h⟩
    · -- w is on the way to `E₁ c₁`
      generalize hk : p - m = k at h
      cases h with
      | refl => exact hA.not_hnf2 hH.of_app hA₁
      | tail s _ => exact hH.stuck s
    · -- `E₁ c₁` reduces to w; E₁ never reaches an Hnf2 within j ≤ m - p steps; lift
      have never₁ : ∀ j, j ≤ m - p → ∀ w', HSN j E₁ w' → ¬ Hnf2 w' := by
        intro j hj w' hw'
        by_cases hp0 : p = 0
        · subst hp0
          have hEq := hp.zero_eq
          cases hEq
          by_cases hjm : j < m
          · exact ih j hjm _ hA₁ w' hw'
          · have : j = m := by omega
            subst this
            exact ihE₀ hA₁ w' hw'
        · exact ih j (by omega) _ hA₁ w' hw'
      obtain ⟨j, E', hj, hj', rfl⟩ := lift (m - p) h fun j hj f g hh =>
        never₁ j hj _ hh (Or.inr (Or.inr ⟨f, g, rfl⟩))
      exact never₁ j hj E' hj' hH.of_app

/-- **Members are head-divergent** (R84 Lemma A1, no-hnf part): no head reduct of a member is `S`, `S f`, `S f g`. -/
theorem AinfClass.never (hA : AinfClass A) : ∀ m E, A E → ∀ w, HSN m E w → ¬ Hnf2 w := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih => exact hA.never_at m ih

theorem AinfClass.noHnf2 (hA : AinfClass A) {t w : Term} (ht : A t) (h : HeadSteps t w) : ¬ Hnf2 w := by
  obtain ⟨n, hn⟩ := h.toN
  exact hA.never n t ht w hn

theorem _root_.HeadSteps.kfree {t u : Term} (hk : KFree t) (h : HeadSteps t u) : KFree u := by
  induction h with
  | refl => exact hk
  | tail s _ ih => exact ih (hk.of_step s.step)

/-- **Closure under head reduction** (R84 Lemma A2, first clause; review n1's coinductive proof). -/
theorem AinfClass.reducts (hA : AinfClass A) : AinfClass (fun u => ∃ t, A t ∧ HeadSteps t u) := by
  refine ⟨fun u ⟨t, ht, hs⟩ => hs.kfree (hA.kfree t ht), ?_⟩
  rintro u ⟨t, ht, htu⟩
  obtain ⟨E, c, hs, hE, hc⟩ := hA.unfold _ ht
  obtain ⟨n, hn⟩ := hs.toN
  obtain ⟨m, hm⟩ := htu.toN
  rcases hn.cmp hm with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨E, c, h.toSteps, ⟨E, hE, .refl E⟩, ⟨c, hc, .refl c⟩⟩
  · obtain ⟨j, E', _, hj', rfl⟩ := lift (m - n) h fun j _ f g hh =>
      hA.noHnf2 hE hh.toSteps (Or.inr (Or.inr ⟨f, g, rfl⟩))
    exact ⟨E', c, .refl _, ⟨E, hE, hj'.toSteps⟩, ⟨c, hc, .refl c⟩⟩

/-- **Closure under application.** -/
theorem AinfClass.sup_app (hA : AinfClass A) :
    AinfClass (fun t => A t ∨ ∃ u v, t = app u v ∧ A u ∧ A v) := by
  refine ⟨?_, ?_⟩
  · rintro t (h | ⟨u, v, rfl, hu, hv⟩)
    · exact hA.kfree t h
    · exact .app (hA.kfree u hu) (hA.kfree v hv)
  · rintro t (h | ⟨u, v, rfl, hu, hv⟩)
    · obtain ⟨E, c, hs, hE, hc⟩ := hA.unfold _ h
      exact ⟨E, c, hs, Or.inl hE, Or.inl hc⟩
    · exact ⟨u, v, .refl _, Or.inl hu, Or.inl hv⟩

-- ## Control 1: the rational term τ = S τ τ τ inhabits the C95 shape

/-- Head steps extended by one rule `τ ⟶ S τ τ τ`, with τ modelled by the inert constant `K`. -/
inductive TStep : Term → Term → Prop
  | root (f g x : Term) : TStep (app (app (app S f) g) x) (app (app f x) (app g x))
  | tau : TStep K (app (app (app S K) K) K)
  | arg {t u : Term} (a : Term) : TStep t u → TStep (app t a) (app u a)

inductive TSteps : Term → Term → Prop
  | refl (t : Term) : TSteps t t
  | tail {t u v : Term} : TStep t u → TSteps u v → TSteps t v

/-- The same coinductive shape over `TStep` (no K-freeness: τ is the only non-S leaf). -/
structure TauClass (A : Term → Prop) : Prop where
  unfold : ∀ t, A t → ∃ E c, TSteps t (app E c) ∧ A E ∧ A c

/-- Applicative terms over τ alone. -/
inductive TauOnly : Term → Prop
  | tau : TauOnly K
  | app {u v : Term} : TauOnly u → TauOnly v → TauOnly (app u v)

/-- **Control 1**: `TauOnly` is a non-empty `TauClass`: τ ⟶ S τ τ τ ⟶ τ τ (τ τ); an application is `E c` already. -/
theorem tauClass_inhabited : TauClass TauOnly ∧ TauOnly K := by
  refine ⟨⟨?_⟩, .tau⟩
  intro t ht
  cases ht with
  | tau =>
    exact ⟨app K K, app K K, .tail .tau (.tail (.root K K K) (.refl _)),
      .app .tau .tau, .app .tau .tau⟩
  | app hu hv => exact ⟨_, _, .refl _, hu, hv⟩

-- ## Control 2: the BEKW algebra has a no-hnf idempotent

/-- **Control 2**: 34 · 34 = 34 in the BEKW table, so {34} is a post-fixed point of X ↦ X ∩ X·X. -/
theorem bekw_cycle : HnfAut.d 34 34 = 34 := by decide

-- ## Bridge to the shared depth certificates (Stage 559)

/-- A K-free term of spine length ≤ 2 is `S`, `S f` or `S f g`. -/
theorem hnf2_of_spine : ∀ {w : Term}, KFree w → spineLength w ≤ 2 → Hnf2 w
  | .S, _, _ => Or.inl rfl
  | .K, hk, _ => absurd hk (by intro h; cases h)
  | .app .S x, _, _ => Or.inr (Or.inl ⟨x, rfl⟩)
  | .app .K _, hk, _ => absurd hk (by intro h; cases h with | app h1 _ => cases h1)
  | .app (.app .S y) x, _, _ => Or.inr (Or.inr ⟨y, x, rfl⟩)
  | .app (.app .K _) _, hk, _ => absurd hk (by
      intro h; cases h with | app h1 _ => cases h1 with | app h2 _ => cases h2)
  | .app (.app (.app _ _) _) _, _, hs => absurd hs (by simp only [spineLength]; omega)

/-- No member of an `AinfClass` has a depth-0 certificate (`ADepth.DepthLE t 0`: a head reduct of spine ≤ 2). -/
theorem AinfClass.not_depthLE_zero (hA : AinfClass A) {t : Term} (ht : A t) : ¬ ADepth.DepthLE t 0 := by
  intro h
  cases h with
  | hnf hw hs => exact hA.noHnf2 ht hw (hnf2_of_spine (hw.kfree (hA.kfree t ht)) hs)

end C95
