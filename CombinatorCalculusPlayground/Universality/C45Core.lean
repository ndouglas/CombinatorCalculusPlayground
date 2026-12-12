--! # Stage 494 (part 1): marked S-terms over arbitrary inert constants — confluence, constant renaming, certification
-- The C45 proof (R48) needs marked terms with more than one kind of inert constant: the tracked hole `Y`, a second
-- inert constant `Z` (the review's I2/M5 variant of the ω-split: the other holes become `Z`, so no no-hnf reasoning is
-- needed), and, for the split lemma, one label per hole. `GT α` is the type of terms over `S` and constants `c a`
-- (`a : α`); constants never reduce and are never inspected by a step.
--
-- * `Step`/`Steps`: S-reduction anywhere; **confluence** (`Steps.confluence`) by parallel reduction (Takahashi).
-- * `map φ`: renaming constants. Steps commute with renaming in both directions (`Step.map`, `Steps.lift`): a
--   reduction of a renamed term lifts to the original term (a step never inspects a constant).
-- * `AppliedP p D`: every constant `c a` with `p a = true` occurs as the function of an application.
--   `CertP p t`: `t` reduces to such a `D`. `CertP.combine`: certified for `p` and for `q` ⇒ for `p || q`
--   (confluence + `AppliedP` is closed under steps). This is the ω-split (ii) of R48 with labelled holes.
import CombinatorCalculusPlayground.Universality.CertAut

namespace C45

/-- terms over `S` and inert constants `c a`. -/
inductive GT (α : Type) where
  | S : GT α
  | c (a : α) : GT α
  | app (f x : GT α) : GT α
deriving DecidableEq

namespace GT

variable {α β : Type}

/-- one S-step anywhere: `S a b c ⟶ a c (b c)`. -/
inductive Step : GT α → GT α → Prop
  | S_red (a b c : GT α) : Step (app (app (app S a) b) c) (app (app a c) (app b c))
  | appL {f f' x : GT α} : Step f f' → Step (app f x) (app f' x)
  | appR {f x x' : GT α} : Step x x' → Step (app f x) (app f x')

/-- zero or more steps. -/
inductive Steps : GT α → GT α → Prop
  | refl (t : GT α) : Steps t t
  | tail {t u v : GT α} : Step t u → Steps u v → Steps t v

theorem Steps.single {t u : GT α} (h : Step t u) : Steps t u := .tail h (.refl u)

theorem Steps.trans {t u v : GT α} (h₁ : Steps t u) (h₂ : Steps u v) : Steps t v := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem Steps.congL {f f' x : GT α} (h : Steps f f') : Steps (app f x) (app f' x) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appL s) ih

theorem Steps.congR {f x x' : GT α} (h : Steps x x') : Steps (app f x) (app f x') := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appR s) ih

theorem Steps.congApp {f f' x x' : GT α} (h₁ : Steps f f') (h₂ : Steps x x') : Steps (app f x) (app f' x') :=
  h₁.congL.trans h₂.congR

-- ## Confluence (parallel reduction, complete development)

inductive Par : GT α → GT α → Prop
  | S : Par S S
  | c (a : α) : Par (c a) (c a)
  | app {t t' u u' : GT α} : Par t t' → Par u u' → Par (app t u) (app t' u')
  | S_red {f f' g g' x x' : GT α} : Par f f' → Par g g' → Par x x' →
      Par (app (app (app S f) g) x) (app (app f' x') (app g' x'))

theorem Par.rfl : ∀ t : GT α, Par t t
  | .S => .S
  | .c a => .c a
  | .app t u => .app (Par.rfl t) (Par.rfl u)

theorem Par.of_step {t u : GT α} (h : Step t u) : Par t u := by
  induction h with
  | S_red f g x => exact .S_red (Par.rfl f) (Par.rfl g) (Par.rfl x)
  | appL _ ih => exact .app ih (Par.rfl _)
  | appR _ ih => exact .app (Par.rfl _) ih

theorem Par.to_steps {t u : GT α} (h : Par t u) : Steps t u := by
  induction h with
  | S => exact .refl _
  | c => exact .refl _
  | app _ _ iht ihu => exact Steps.congApp iht ihu
  | S_red _ _ _ ihf ihg ihx =>
    exact .tail (.S_red ..) (Steps.congApp (Steps.congApp ihf ihx) (Steps.congApp ihg ihx))

/-- the complete development. -/
def dev : GT α → GT α
  | .app (.app (.app .S f) g) x => .app (.app (dev f) (dev x)) (.app (dev g) (dev x))
  | .app t u => .app (dev t) (dev u)
  | t => t

theorem Par.S_inv {w : GT α} (h : Par GT.S w) : w = GT.S := by cases h; rfl

theorem Par.triangle : ∀ {t u : GT α}, Par t u → Par u (dev t) := by
  intro t u h
  induction h with
  | S => exact .S
  | c a => exact .c a
  | S_red _ _ _ ihf ihg ihx => simpa only [dev] using Par.app (Par.app ihf ihx) (Par.app ihg ihx)
  | @app a a' b b' hl hr ihl ihr =>
    cases a with
    | S => exact .app ihl ihr
    | c _ => exact .app ihl ihr
    | app c d =>
      cases c with
      | S => exact .app ihl ihr
      | c _ => exact .app ihl ihr
      | app e f =>
        cases e with
        | c _ => exact .app ihl ihr
        | app _ _ => exact .app ihl ihr
        | S =>
          cases hl with
          | app hw hd =>
            cases hw with
            | app hS hf =>
              obtain rfl := Par.S_inv hS
              simp only [dev] at ihl ⊢
              cases ihl with
              | app h1 h2 =>
                cases h1 with
                | app _ hf' => exact .S_red hf' h2 ihr

theorem Par.diamond {t u v : GT α} (hu : Par t u) (hv : Par t v) : ∃ w, Par u w ∧ Par v w :=
  ⟨dev t, hu.triangle, hv.triangle⟩

inductive Pars : GT α → GT α → Prop
  | refl (t : GT α) : Pars t t
  | tail {t u v : GT α} : Par t u → Pars u v → Pars t v

theorem Pars.strip {t u v : GT α} (hu : Par t u) (hv : Pars t v) : ∃ w, Pars u w ∧ Par v w := by
  induction hv generalizing u with
  | refl => exact ⟨u, .refl u, hu⟩
  | tail hp _ ih =>
    obtain ⟨w₁, huw₁, hpw₁⟩ := Par.diamond hu hp
    obtain ⟨w, hww, hvw⟩ := ih hpw₁
    exact ⟨w, .tail huw₁ hww, hvw⟩

theorem Pars.diamond {t u v : GT α} (hu : Pars t u) (hv : Pars t v) : ∃ w, Pars u w ∧ Pars v w := by
  induction hu generalizing v with
  | refl => exact ⟨v, hv, .refl v⟩
  | tail hp _ ih =>
    obtain ⟨w₁, hw₁, hvw₁⟩ := Pars.strip hp hv
    obtain ⟨w, huw, hw₁w⟩ := ih hw₁
    exact ⟨w, huw, .tail hvw₁ hw₁w⟩

theorem Steps.to_pars {t u : GT α} (h : Steps t u) : Pars t u := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (Par.of_step s) ih

theorem Pars.to_steps {t u : GT α} (h : Pars t u) : Steps t u := by
  induction h with
  | refl => exact .refl _
  | tail hp _ ih => exact hp.to_steps.trans ih

/-- **Confluence** of S-reduction over inert constants [kernel]. -/
theorem Steps.confluence {t u v : GT α} (h₁ : Steps t u) (h₂ : Steps t v) : ∃ w, Steps u w ∧ Steps v w := by
  obtain ⟨w, hw₁, hw₂⟩ := Pars.diamond h₁.to_pars h₂.to_pars
  exact ⟨w, hw₁.to_steps, hw₂.to_steps⟩

-- ## Renaming constants

/-- rename the constants. -/
def map (φ : α → β) : GT α → GT β
  | .S => .S
  | .c a => .c (φ a)
  | .app f x => .app (map φ f) (map φ x)

theorem Step.map (φ : α → β) {t u : GT α} (h : Step t u) : Step (t.map φ) (u.map φ) := by
  induction h with
  | S_red a b c => exact .S_red _ _ _
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem Steps.map (φ : α → β) {t u : GT α} (h : Steps t u) : Steps (t.map φ) (u.map φ) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (s.map φ) ih

theorem map_eq_S {φ : α → β} : ∀ {t : GT α}, t.map φ = .S → t = .S
  | .S, _ => rfl
  | .c _, h => by simp [GT.map] at h
  | .app _ _, h => by simp [GT.map] at h

theorem map_eq_app {φ : α → β} : ∀ {t : GT α} {f x : GT β}, t.map φ = .app f x →
    ∃ f' x', t = .app f' x' ∧ f'.map φ = f ∧ x'.map φ = x
  | .S, _, _, h => by simp [GT.map] at h
  | .c _, _, _, h => by simp [GT.map] at h
  | .app f' x', _, _, h => by
    simp only [GT.map, app.injEq] at h
    exact ⟨f', x', rfl, h.1, h.2⟩

theorem Step.lift_aux {φ : α → β} {T v : GT β} (h : Step T v) :
    ∀ {t : GT α}, t.map φ = T → ∃ u, Step t u ∧ u.map φ = v := by
  induction h with
  | S_red a b c =>
    intro t ht
    obtain ⟨f₁, c', rfl, hf₁, rfl⟩ := map_eq_app ht
    obtain ⟨f₂, b', rfl, hf₂, rfl⟩ := map_eq_app hf₁
    obtain ⟨s, a', rfl, hs, rfl⟩ := map_eq_app hf₂
    obtain rfl := map_eq_S hs
    exact ⟨_, .S_red a' b' c', rfl⟩
  | appL _ ih =>
    intro t ht
    obtain ⟨f', x', rfl, rfl, rfl⟩ := map_eq_app ht
    obtain ⟨u, hu, rfl⟩ := ih rfl
    exact ⟨_, .appL hu, rfl⟩
  | appR _ ih =>
    intro t ht
    obtain ⟨f', x', rfl, rfl, rfl⟩ := map_eq_app ht
    obtain ⟨u, hu, rfl⟩ := ih rfl
    exact ⟨_, .appR hu, rfl⟩

/-- **A step of a renamed term lifts** (a step never inspects a constant). -/
theorem Step.lift {φ : α → β} {t : GT α} {v : GT β} (h : Step (t.map φ) v) : ∃ u, Step t u ∧ u.map φ = v :=
  Step.lift_aux h rfl

theorem Steps.lift {φ : α → β} {t : GT α} {v : GT β} (h : Steps (t.map φ) v) : ∃ u, Steps t u ∧ u.map φ = v := by
  generalize hT : t.map φ = T at h
  induction h generalizing t with
  | refl => exact ⟨t, .refl t, hT⟩
  | tail s _ ih =>
    subst hT
    obtain ⟨u₁, hu₁, rfl⟩ := Step.lift s
    obtain ⟨u, hu, rfl⟩ := ih rfl
    exact ⟨u, .tail hu₁ hu, rfl⟩

theorem map_map (φ : α → β) {γ : Type} (ψ : β → γ) : ∀ t : GT α, (t.map φ).map ψ = t.map (ψ ∘ φ)
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [GT.map, map_map φ ψ f, map_map φ ψ x]

-- ## Applied constants and certification

/-- `t` is a constant. -/
def IsC : GT α → Prop
  | .c _ => True
  | _ => False

theorem isC_map {φ : α → β} : ∀ {t : GT α}, IsC (t.map φ) ↔ IsC t
  | .S => Iff.rfl
  | .c _ => Iff.rfl
  | .app _ _ => Iff.rfl

/-- every constant `c a` with `p a = true` is the function of an application. -/
def AppliedP (p : α → Bool) : GT α → Prop
  | .S => True
  | .c a => p a = false
  | .app f x => (IsC f ∨ AppliedP p f) ∧ AppliedP p x

/-- `t` reduces to a term in which every `p`-constant is applied. -/
def CertP (p : α → Bool) (t : GT α) : Prop := ∃ D, Steps t D ∧ AppliedP p D

theorem AppliedP.step {p : α → Bool} {t u : GT α} (h : Step t u) (ht : AppliedP p t) : AppliedP p u := by
  induction h with
  | S_red a b c =>
    simp only [AppliedP, IsC, false_or, true_and] at ht ⊢
    obtain ⟨⟨ha, hb⟩, hc⟩ := ht
    refine ⟨⟨?_, hc⟩, ?_, hc⟩
    · cases a with
      | c _ => exact Or.inl trivial
      | _ => exact Or.inr ha
    · cases b with
      | c _ => exact Or.inl trivial
      | _ => exact Or.inr hb
  | @appL f f' x s ih =>
    simp only [AppliedP] at ht ⊢
    refine ⟨?_, ht.2⟩
    rcases ht.1 with hc | hf
    · cases s <;> simp [IsC] at hc
    · exact Or.inr (ih hf)
  | appR _ ih =>
    simp only [AppliedP] at ht ⊢
    exact ⟨ht.1, ih ht.2⟩

theorem AppliedP.steps {p : α → Bool} {t u : GT α} (h : Steps t u) (ht : AppliedP p t) : AppliedP p u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (ht.step s)

/-- certification is closed backwards under steps. -/
theorem CertP.of_steps {p : α → Bool} {t u : GT α} (h : Steps t u) (hu : CertP p u) : CertP p t :=
  let ⟨D, hD, ha⟩ := hu; ⟨D, h.trans hD, ha⟩

theorem CertP.app {p : α → Bool} {f x : GT α} (hf : CertP p f) (hx : CertP p x) : CertP p (.app f x) := by
  obtain ⟨F, hF, haF⟩ := hf
  obtain ⟨X, hX, haX⟩ := hx
  exact ⟨.app F X, Steps.congApp hF hX, Or.inr haF, haX⟩

theorem AppliedP.or {p q : α → Bool} : ∀ {t : GT α}, AppliedP p t → AppliedP q t → AppliedP (fun a => p a || q a) t
  | .S, _, _ => trivial
  | .c a, hp, hq => by simp only [AppliedP] at hp hq ⊢; simp [hp, hq]
  | .app f x, hp, hq => by
    simp only [AppliedP] at hp hq ⊢
    refine ⟨?_, AppliedP.or hp.2 hq.2⟩
    rcases hp.1 with h | h
    · exact Or.inl h
    · rcases hq.1 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (AppliedP.or h h')

/-- **Combination** [kernel]: certified for `p` and for `q` ⇒ certified for `p || q` (confluence). -/
theorem CertP.combine {p q : α → Bool} {t : GT α} (hp : CertP p t) (hq : CertP q t) :
    CertP (fun a => p a || q a) t := by
  obtain ⟨D₁, h₁, a₁⟩ := hp
  obtain ⟨D₂, h₂, a₂⟩ := hq
  obtain ⟨W, hW₁, hW₂⟩ := Steps.confluence h₁ h₂
  exact ⟨W, h₁.trans hW₁, AppliedP.or (a₁.steps hW₁) (a₂.steps hW₂)⟩

theorem AppliedP.map {φ : α → β} {p : β → Bool} : ∀ {t : GT α}, AppliedP p (t.map φ) ↔ AppliedP (p ∘ φ) t
  | .S => Iff.rfl
  | .c _ => Iff.rfl
  | .app f x => by
    simp only [GT.map, AppliedP, isC_map, AppliedP.map (t := f), AppliedP.map (t := x)]

/-- certification of a renamed term lifts to the original term. -/
theorem CertP.of_map {φ : α → β} {p : β → Bool} {t : GT α} (h : CertP p (t.map φ)) : CertP (p ∘ φ) t := by
  obtain ⟨D, hD, ha⟩ := h
  obtain ⟨u, hu, rfl⟩ := Steps.lift hD
  exact ⟨u, hu, AppliedP.map.mp ha⟩

theorem CertP.map {φ : α → β} {p : β → Bool} {t : GT α} (h : CertP (p ∘ φ) t) : CertP p (t.map φ) := by
  obtain ⟨D, hD, ha⟩ := h
  exact ⟨D.map φ, hD.map φ, AppliedP.map.mpr ha⟩

theorem AppliedP.mono {p q : α → Bool} (hpq : ∀ a, q a = true → p a = true) :
    ∀ {t : GT α}, AppliedP p t → AppliedP q t
  | .S, _ => trivial
  | .c a, h => by
    simp only [AppliedP] at h ⊢
    cases hq : q a
    · rfl
    · simp [hpq a hq] at h
  | .app f x, h => by
    simp only [AppliedP] at h ⊢
    exact ⟨h.1.imp id (AppliedP.mono hpq), AppliedP.mono hpq h.2⟩

theorem CertP.mono {p q : α → Bool} (hpq : ∀ a, q a = true → p a = true) {t : GT α} (h : CertP p t) : CertP q t :=
  let ⟨D, hD, ha⟩ := h; ⟨D, hD, ha.mono hpq⟩

/-- every term is certified for the empty predicate. -/
theorem AppliedP.none : ∀ t : GT α, AppliedP (fun _ => false) t
  | .S => trivial
  | .c _ => rfl
  | .app f x => ⟨Or.inr (AppliedP.none f), AppliedP.none x⟩

/-- every constant satisfies `pr`. -/
def AllC (pr : α → Prop) : GT α → Prop
  | .S => True
  | .c a => pr a
  | .app f x => AllC pr f ∧ AllC pr x

theorem AllC.step {pr : α → Prop} {t u : GT α} (h : Step t u) (ht : AllC pr t) : AllC pr u := by
  induction h with
  | S_red a b c =>
    simp only [AllC, true_and] at ht ⊢
    exact ⟨⟨ht.1.1, ht.2⟩, ht.1.2, ht.2⟩
  | appL _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ ih => exact ⟨ht.1, ih ht.2⟩

theorem AllC.steps {pr : α → Prop} {t u : GT α} (h : Steps t u) (ht : AllC pr t) : AllC pr u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (ht.step s)

/-- `AppliedP` is monotone along the constants that actually occur. -/
theorem AppliedP.mono_on {p q : α → Bool} :
    ∀ {t : GT α}, AllC (fun a => q a = true → p a = true) t → AppliedP p t → AppliedP q t
  | .S, _, _ => trivial
  | .c a, hc, h => by
    simp only [AppliedP, AllC] at h hc ⊢
    cases hq : q a
    · rfl
    · simp [hc hq] at h
  | .app f x, hc, h => by
    simp only [AppliedP, AllC] at h hc ⊢
    exact ⟨h.1.imp id (AppliedP.mono_on hc.1), AppliedP.mono_on hc.2 h.2⟩

theorem map_id' {φ : α → α} (hφ : ∀ a, φ a = a) : ∀ t : GT α, t.map φ = t
  | .S => rfl
  | .c a => by simp [GT.map, hφ]
  | .app f x => by simp only [GT.map, map_id' hφ f, map_id' hφ x]

theorem map_congr {φ ψ : α → β} (hφ : ∀ a, φ a = ψ a) : ∀ t : GT α, t.map φ = t.map ψ
  | .S => rfl
  | .c a => by simp [GT.map, hφ]
  | .app f x => by simp only [GT.map, map_congr hφ f, map_congr hφ x]

end GT

end C45
