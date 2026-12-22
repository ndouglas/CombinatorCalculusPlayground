import CombinatorCalculusPlayground.Universality.JoinRhSuf

/-!
# Stage 586 (R111 / R112): C121 ⟸ C122 via the rightmost INF path

Promoted from the R112 prototype (Stage 585, reviewed once: 0 B / 1 m, applied), which formalises R111's reduction
(Stage 584, paper, reviewed once). Imports only `Universality.JoinRhSuf`; no existing module is edited.
Axioms ⊆ [propext, Quot.sound]. Port renames (name clashes listed by the review): `Stuck` → `RStuck` (vs `C92.Stuck`;
with `rstuck_S`, `rstuck_Sa`, `rstuck_app_steps`, `RStuckSpine`, `rstuckB`, …), `RSp` → `RSpine`, `HStep` / `HSteps` →
`GHStep` / `GHSteps`, `ParI` → `GParI`, `IsS2` / `isS2` → `IsGS2` / `isGS2`, `steps_S2` → `gsteps_S2`; the bound
variable of `C122` / `C122R` (the embedded τ, not the atom) is `X`.

Terms are `C45.GT Nat` (S and inert constants); the free atom is `x = GT.c 1` (`xA`, as in `TwinKappa.Free.TwinAt 1`).

Main results [kernel]:

* **`c121_of_c122 : C122 → JoinRhSuf.C121`** (headline), and the stronger `c121_of_c122R : C122R → JoinRhSuf.C121`;
  `rhSuf_of_C122`: under C122, rh-SUF for every `TwinEQ.FreeTwin` pair. `C122` / `C122R` are `Prop` definitions
  (open conjectures) used only as explicit hypotheses.
* `RStuck G`: `G` never reduces to any `S p q`. `RPath t n` (relational rightmost path): `t ⟶* x` (n = 0), or
  `t ⟶* G b` with `RStuck G` and `RPath b (n-1)`.
* **Lemma J** `RPath.of_join` / `rpath_iff_of_join`: `RPath` is a joinability invariant (only CR on `GT`,
  `C45.GT.Steps.confluence`, and the componentwise-reduct lemma `rstuck_app_steps`). `RPath.unique`: the length is
  unique. **Lemma P** `RPath.spine`: a proper right-spine node has a strictly shorter path.
* **Theorem A** `theoremA`: `τ = S a₁ (… (S a_k σ))`, `k ≥ 1` (`GChain`, the `GT` copy of `JoinRhSuf.SabExt`), and
  `RPath (σ x) n` ⇒ `σ x`, `τ x` not joinable. No normality hypothesis.
* The paper's head-reduction path: `GHStep`, `RootFin`, `HPath`; **`HPath.rpath : HPath t n → RPath t n`** via head
  normalisation for `S p q` targets on `GT` (`headSteps_of_S2`, Takahashi-style, following
  `HeadNorm.headSteps_of_hnf`). `C122` (head-reduction path, R111 §3) and `C122R` (relational); `c122R_of_c122`.
* Reformulations: `rpath_iff_reduct` (a path of length `n` exists iff some reduct is `G₁ (… (G_n x))` with every `G_i`
  stuck) and `rpath_of_nf` (the relational path is finite whenever `τ x` has a normal form; for C122R).

Witnesses (non-vacuity): a sound checker `pathRun` (fuel-bounded head reduction; `pathRun_sound`) certifies `HPath`
instances by `decide`: `S S S x` (L = 2), P1a = `S (S (S S) S) (S S S)` (L = 6), the P1 and Q1 sides (L = 6 / 6 and
8 / 8); Theorem A's hypotheses and conclusion at (S S S, P1a) (`theoremA_P1a`); `RStuck` is inhabited; C122's
instances at the sides of P1 and Q1 (`c122_at_p1_q1`), which are `FreeTwin` (`freeTwin_witnesses`). C122 itself is
open.
-/

set_option autoImplicit false

open Term

namespace RightPath

open C45 (GT)
open TwinKappa.Free (Join)

local infixl:100 " ⬝ " => C45.GT.app

/-- the inert atom `x`. -/
abbrev xA : GT Nat := GT.c 1

-- ## 0. Shape facts on `GT`

theorem steps_c {a : Nat} {v : GT Nat} (h : GT.Steps (GT.c a) v) : v = GT.c a := by
  cases h with
  | refl => rfl
  | tail s _ => cases s

theorem steps_S {v : GT Nat} (h : GT.Steps GT.S v) : v = GT.S := by
  cases h with
  | refl => rfl
  | tail s _ => cases s

theorem step_Sa {a v : GT Nat} (h : GT.Step (GT.S ⬝ a) v) : ∃ a', v = GT.S ⬝ a' ∧ GT.Step a a' := by
  cases h with
  | appL s => cases s
  | appR s => exact ⟨_, rfl, s⟩

theorem steps_Sa {a v : GT Nat} (h : GT.Steps (GT.S ⬝ a) v) : ∃ a', v = GT.S ⬝ a' := by
  generalize e : GT.S ⬝ a = t at h
  induction h generalizing a with
  | refl => exact ⟨a, e.symm⟩
  | tail s _ ih =>
    subst e
    obtain ⟨a₁, rfl, _⟩ := step_Sa s
    exact ih rfl

theorem step_S2 {a b v : GT Nat} (h : GT.Step (GT.S ⬝ a ⬝ b) v) : ∃ a' b', v = GT.S ⬝ a' ⬝ b' := by
  cases h with
  | appL s => obtain ⟨a', rfl, _⟩ := step_Sa s; exact ⟨a', b, rfl⟩
  | appR _ => exact ⟨a, _, rfl⟩

theorem gsteps_S2 {a b v : GT Nat} (h : GT.Steps (GT.S ⬝ a ⬝ b) v) : ∃ a' b', v = GT.S ⬝ a' ⬝ b' := by
  generalize e : GT.S ⬝ a ⬝ b = t at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, e.symm⟩
  | tail s _ ih =>
    subst e
    obtain ⟨a₁, b₁, rfl⟩ := step_S2 s
    exact ih rfl

/-- constant-headed terms `c a M₁ … M_k`. -/
inductive CHead : GT Nat → Prop
  | c (a : Nat) : CHead (GT.c a)
  | app {f : GT Nat} (x : GT Nat) : CHead f → CHead (f ⬝ x)

theorem CHead.step {t u : GT Nat} (h : CHead t) (s : GT.Step t u) : CHead u := by
  induction h generalizing u with
  | c a => cases s
  | app x hf ih =>
    cases s with
    | S_red a b c => cases hf with | app _ h => cases h with | app _ h => cases h
    | appL s => exact .app _ (ih s)
    | appR _ => exact .app _ hf

theorem CHead.steps {t u : GT Nat} (h : GT.Steps t u) (ht : CHead t) : CHead u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (ht.step s)

-- ## 1. `RStuck` and the componentwise-reduct lemma

/-- `G` never reduces to any `S p q` (so no root redex ever forms in `G b`). -/
def RStuck (G : GT Nat) : Prop := ∀ p q : GT Nat, ¬ GT.Steps G (GT.S ⬝ p ⬝ q)

theorem RStuck.steps {G G' : GT Nat} (h : RStuck G) (s : GT.Steps G G') : RStuck G' :=
  fun p q s' => h p q (s.trans s')

/-- `RStuck` is closed backwards under reduction (CR). -/
theorem RStuck.of_steps {G G' : GT Nat} (s : GT.Steps G G') (h : RStuck G') : RStuck G := by
  intro p q s'
  obtain ⟨w, h1, h2⟩ := GT.Steps.confluence s s'
  obtain ⟨p', q', rfl⟩ := gsteps_S2 h2
  exact h p' q' h1

theorem rstuck_S : RStuck GT.S := fun p q h => by have := steps_S h; cases this

theorem rstuck_Sa (a : GT Nat) : RStuck (GT.S ⬝ a) := fun p q h => by
  obtain ⟨a', e⟩ := steps_Sa h
  cases e

theorem CHead.rstuck {G : GT Nat} (h : CHead G) : RStuck G := fun p q s => by
  have := CHead.steps s h
  cases this with | app _ h => cases h with | app _ h => cases h

/-- **Componentwise reducts**: if `G` is stuck, every reduct of `G b` is `G' b'` with `G ⟶* G'`, `b ⟶* b'`. -/
theorem rstuck_app_steps {G b w : GT Nat} (hG : RStuck G) (h : GT.Steps (G ⬝ b) w) :
    ∃ G' b', w = G' ⬝ b' ∧ GT.Steps G G' ∧ GT.Steps b b' := by
  generalize e : G ⬝ b = t at h
  induction h generalizing G b with
  | refl => exact ⟨G, b, e.symm, .refl _, .refl _⟩
  | tail s _ ih =>
    subst e
    cases s with
    | S_red a c d => exact absurd (GT.Steps.refl _) (hG a c)
    | appL s =>
      obtain ⟨G', b', rfl, h1, h2⟩ := ih (hG.steps (.single s)) rfl
      exact ⟨G', b', rfl, .tail s h1, h2⟩
    | appR s =>
      obtain ⟨G', b', rfl, h1, h2⟩ := ih hG rfl
      exact ⟨G', b', rfl, h1, .tail s h2⟩

-- ## 2. The relational rightmost path and Lemma J

/-- `RPath t n`: the rightmost INF path of `t` reaches the atom `x` at step `n`. -/
inductive RPath : GT Nat → Nat → Prop
  | leaf {t : GT Nat} : GT.Steps t xA → RPath t 0
  | next {t G b : GT Nat} {n : Nat} : GT.Steps t (G ⬝ b) → RStuck G → RPath b n → RPath t (n + 1)

/-- **Lemma J** [kernel]: the rightmost path is a joinability invariant (CR on `GT` only). -/
theorem RPath.of_join {t : GT Nat} {n : Nat} (h : RPath t n) : ∀ {u : GT Nat}, Join t u → RPath u n := by
  induction h with
  | leaf s =>
    intro u hj
    obtain ⟨w, hw, hu⟩ := hj
    obtain ⟨z, h1, h2⟩ := GT.Steps.confluence s hw
    obtain rfl := steps_c h1
    exact .leaf (hu.trans h2)
  | next s hG _ ih =>
    intro u hj
    obtain ⟨w, hw, hu⟩ := hj
    obtain ⟨z, h1, h2⟩ := GT.Steps.confluence s hw
    obtain ⟨G', b', rfl, hGG, hbb⟩ := rstuck_app_steps hG h1
    exact .next (hu.trans h2) (hG.steps hGG) (ih ⟨b', hbb, .refl _⟩)

theorem Join.symm' {t u : GT Nat} (h : Join t u) : Join u t := let ⟨w, a, b⟩ := h; ⟨w, b, a⟩

/-- **Lemma J, iff form** [kernel]. -/
theorem rpath_iff_of_join {t u : GT Nat} (h : Join t u) (n : Nat) : RPath t n ↔ RPath u n :=
  ⟨fun p => p.of_join h, fun p => p.of_join (Join.symm' h)⟩

theorem RPath.of_steps {t u : GT Nat} {n : Nat} (h : RPath t n) (s : GT.Steps u t) : RPath u n :=
  h.of_join ⟨t, .refl _, s⟩

/-- the length is unique. -/
theorem RPath.unique {t : GT Nat} {n : Nat} (h : RPath t n) : ∀ {m : Nat}, RPath t m → n = m := by
  induction h with
  | leaf s =>
    intro m h'
    cases h' with
    | leaf => rfl
    | next s' hG _ =>
      exfalso
      obtain ⟨z, h1, h2⟩ := GT.Steps.confluence s s'
      obtain rfl := steps_c h1
      obtain ⟨_, _, e, _⟩ := rstuck_app_steps hG h2
      cases e
  | next s hG hb ih =>
    intro m h'
    cases h' with
    | leaf s' =>
      exfalso
      obtain ⟨z, h1, h2⟩ := GT.Steps.confluence s' s
      obtain rfl := steps_c h1
      obtain ⟨_, _, e, _⟩ := rstuck_app_steps hG h2
      cases e
    | next s' hG' hb' =>
      obtain ⟨z, h1, h2⟩ := GT.Steps.confluence s s'
      obtain ⟨G₁, b₁, rfl, _, hb₁⟩ := rstuck_app_steps hG h1
      obtain ⟨G₂, b₂, e, _, hb₂⟩ := rstuck_app_steps hG' h2
      obtain ⟨rfl, rfl⟩ := GT.app.inj e
      exact congrArg (· + 1) (ih (hb'.of_join ⟨b₁, hb₂, hb₁⟩))

-- ## 3. Lemma P (suffix passage)

/-- `RSpine t s`: `s` is a proper right-spine node of `t`. -/
inductive RSpine : GT Nat → GT Nat → Prop
  | base (A s : GT Nat) : RSpine (A ⬝ s) s
  | step (A : GT Nat) {t s : GT Nat} : RSpine t s → RSpine (A ⬝ t) s

/-- a step keeps a (reduct of the) right-spine node on the right spine: the current argument is only ever
consumed as an S-redex's third argument, and then sits unchanged as the last argument of `q b`. -/
theorem RSpine.step1 {t s : GT Nat} (h : RSpine t s) : ∀ {w : GT Nat}, GT.Step t w → ∃ s', RSpine w s' ∧ GT.Steps s s' := by
  induction h with
  | base A s =>
    intro w st
    cases st with
    | S_red a b _ => exact ⟨s, .step _ (.base _ _), .refl _⟩
    | appL _ => exact ⟨s, .base _ _, .refl _⟩
    | appR st => exact ⟨_, .base _ _, .single st⟩
  | step A h ih =>
    intro w st
    cases st with
    | S_red a b _ => exact ⟨_, .step _ (.step _ h), .refl _⟩
    | appL _ => exact ⟨_, .step _ h, .refl _⟩
    | appR st =>
      obtain ⟨s', h', hs⟩ := ih st
      exact ⟨s', .step _ h', hs⟩

theorem RSpine.steps {t w : GT Nat} (h : GT.Steps t w) : ∀ {s : GT Nat}, RSpine t s → ∃ s', RSpine w s' ∧ GT.Steps s s' := by
  induction h with
  | refl => intro s hs; exact ⟨s, hs, .refl _⟩
  | tail st _ ih =>
    intro s hs
    obtain ⟨s₁, h₁, hs₁⟩ := hs.step1 st
    obtain ⟨s', h', hs'⟩ := ih h₁
    exact ⟨s', h', hs₁.trans hs'⟩

/-- **Lemma P** [kernel]: a proper right-spine node has a strictly shorter path. -/
theorem RPath.spine {t : GT Nat} {n : Nat} (h : RPath t n) : ∀ {s : GT Nat}, RSpine t s → ∃ m, m < n ∧ RPath s m := by
  induction h with
  | leaf st =>
    intro s hs
    obtain ⟨s', hs', _⟩ := RSpine.steps st hs
    cases hs'
  | @next t G b n st _ hb ih =>
    intro s hs
    obtain ⟨s', hs', hss⟩ := RSpine.steps st hs
    cases hs' with
    | base => exact ⟨n, Nat.lt_succ_self n, hb.of_steps hss⟩
    | step _ h' =>
      obtain ⟨m, hm, hp⟩ := ih h'
      exact ⟨m, by omega, hp.of_steps hss⟩

-- ## 4. Theorem A

/-- `GChain σ τ`: `τ = S a₁ (S a₂ (… (S a_k σ)))`, `k ≥ 1` (the `GT` copy of `JoinRhSuf.SabExt`). -/
inductive GChain : GT Nat → GT Nat → Prop
  | base (a σ : GT Nat) : GChain σ (GT.S ⬝ a ⬝ σ)
  | step (a : GT Nat) {σ τ : GT Nat} : GChain σ τ → GChain σ (GT.S ⬝ a ⬝ τ)

theorem GChain.descend {σ τ : GT Nat} (h : GChain σ τ) :
    ∀ {n : Nat}, RPath (τ ⬝ xA) n → ∃ m, m < n ∧ RPath (σ ⬝ xA) m := by
  induction h with
  | base a σ =>
    intro n hp
    have h1 : RPath (a ⬝ xA ⬝ (σ ⬝ xA)) n := hp.of_join ⟨_, .single (.S_red _ _ _), .refl _⟩
    exact h1.spine (.base _ _)
  | step a _ ih =>
    intro n hp
    have h1 : RPath (a ⬝ xA ⬝ (_ ⬝ xA)) n := hp.of_join ⟨_, .single (.S_red _ _ _), .refl _⟩
    obtain ⟨m', hm', hp'⟩ := h1.spine (.base _ _)
    obtain ⟨m, hm, hpm⟩ := ih hp'
    exact ⟨m, by omega, hpm⟩

/-- **Theorem A** [kernel]: a chain extension whose lower side has a finite rightmost path is not joinable
at the free atom. No normality hypothesis. -/
theorem theoremA {σ τ : GT Nat} (hc : GChain σ τ) {n : Nat} (hp : RPath (σ ⬝ xA) n) :
    ¬ Join (σ ⬝ xA) (τ ⬝ xA) := by
  intro hj
  obtain ⟨m, hm, hpm⟩ := hc.descend (hp.of_join hj)
  have := hp.unique hpm
  omega

/-- `SabExt` on `Term` is `GChain` on the `GT` copies. -/
theorem gchain_of_sabExt {σ τ : Term} (h : JoinRhSuf.SabExt σ τ) :
    ∀ {x y : GT Nat}, TwinKappa.emb σ = some x → TwinKappa.emb τ = some y → GChain x y := by
  induction h with
  | base a t =>
    intro x y hx hy
    obtain ⟨f', y', hf, hy', rfl⟩ := TwinEQ.emb_app hy
    obtain ⟨g', a', hg, _, rfl⟩ := TwinEQ.emb_app hf
    simp only [TwinKappa.emb, Option.some.injEq] at hg
    subst hg
    rw [hx, Option.some.injEq] at hy'
    subst hy'
    exact .base _ _
  | step a _ ih =>
    intro x y hx hy
    obtain ⟨f', y', hf, hy', rfl⟩ := TwinEQ.emb_app hy
    obtain ⟨g', a', hg, _, rfl⟩ := TwinEQ.emb_app hf
    simp only [TwinKappa.emb, Option.some.injEq] at hg
    subst hg
    exact .step _ (ih hx hy')

/-- **C121 for every chain extension whose lower side has a finite rightmost path** [kernel]. -/
theorem not_sabExt_of_rpath {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) {x₁ : GT Nat}
    (h₁ : TwinKappa.emb τ₁ = some x₁) {n : Nat} (hp : RPath (x₁ ⬝ xA) n) : ¬ JoinRhSuf.SabExt τ₁ τ₂ := by
  intro hs
  obtain ⟨y₁, y₂, e₁, e₂, hj⟩ := ft.tw
  rw [h₁, Option.some.injEq] at e₁
  subst e₁
  exact theoremA (gchain_of_sabExt hs h₁ e₂) hp hj

/-- **C122, relational form**: for every closed normal K-free τ (K-free: `emb τ = some x`), `τ x` has a finite
rightmost path (`X` is the embedded τ; the atom is `xA`). -/
def C122R : Prop := ∀ τ : Term, NormalForm τ → ∀ X : GT Nat, TwinKappa.emb τ = some X → ∃ n, RPath (X ⬝ xA) n

theorem c121_of_c122R (h : C122R) : JoinRhSuf.C121 := fun τ₁ _ ft => by
  obtain ⟨x₁, _, h₁, _, _⟩ := ft.tw
  obtain ⟨n, hp⟩ := h τ₁ ft.n₁ x₁ h₁
  exact not_sabExt_of_rpath ft h₁ hp

-- ## 4b. Two reformulations of C122 (Task 2)

/-- `RStuckSpine w n`: `w = G₁ (G₂ (… (G_n x)))` with every `G_i` stuck. -/
inductive RStuckSpine : GT Nat → Nat → Prop
  | leaf : RStuckSpine xA 0
  | next {G b : GT Nat} {n : Nat} : RStuck G → RStuckSpine b n → RStuckSpine (G ⬝ b) (n + 1)

theorem RStuckSpine.rpath {w : GT Nat} {n : Nat} (h : RStuckSpine w n) : RPath w n := by
  induction h with
  | leaf => exact .leaf (.refl _)
  | next hG _ ih => exact .next (.refl _) hG ih

/-- **C122 is "τ x has a right-stuck reduct"** [kernel]: a finite rightmost path of length `n` exists iff
some reduct of `t` has a right spine of `n` stuck operators ending in `x`. -/
theorem rpath_iff_reduct {t : GT Nat} {n : Nat} : RPath t n ↔ ∃ w, GT.Steps t w ∧ RStuckSpine w n := by
  constructor
  · intro h
    induction h with
    | leaf s => exact ⟨xA, s, .leaf⟩
    | next s hG _ ih =>
      obtain ⟨w, hw, hs⟩ := ih
      exact ⟨_, s.trans hw.congR, .next hG hs⟩
  · rintro ⟨w, hw, hs⟩
    exact hs.rpath.of_steps hw

/-- the rightmost leaf is the atom `x`. -/
def RLeafX : GT Nat → Prop
  | .c a => a = 1
  | .S => False
  | .app _ b => RLeafX b

theorem RLeafX.step {t u : GT Nat} (s : GT.Step t u) (h : RLeafX t) : RLeafX u := by
  induction s with
  | S_red a b c => exact h
  | appL _ => exact h
  | appR _ ih => exact ih h

theorem RLeafX.steps {t u : GT Nat} (s : GT.Steps t u) (h : RLeafX t) : RLeafX u := by
  induction s with
  | refl => exact h
  | tail s _ ih => exact ih (h.step s)

theorem rpath_of_normal : ∀ {w : GT Nat}, TwinKappa.Free.Normal w → RLeafX w → ∃ n, RPath w n
  | .c a, _, h => by
    simp only [RLeafX] at h
    subst h
    exact ⟨0, .leaf (.refl _)⟩
  | .S, _, h => h.elim
  | .app G b, hn, h => by
    have hG : TwinKappa.Free.Normal G := fun u s => hn _ (.appL s)
    have hb : TwinKappa.Free.Normal b := fun u s => hn _ (.appR s)
    have sG : RStuck G := by
      intro p q s
      have e := hG.steps_eq s
      subst e
      exact hn _ (.S_red _ _ _)
    obtain ⟨n, hp⟩ := rpath_of_normal hb h
    exact ⟨n + 1, .next (.refl _) sG hp⟩

/-- **C122 holds whenever `τ x` has a normal form** [kernel]; so C122R needs only the `NoNf` τ. -/
theorem rpath_of_nf {x n : GT Nat} (hn : TwinKappa.Free.Normal n) (hs : GT.Steps (x ⬝ xA) n) :
    ∃ m, RPath (x ⬝ xA) m := by
  obtain ⟨m, hp⟩ := rpath_of_normal hn (RLeafX.steps hs (show RLeafX (x ⬝ xA) from rfl))
  exact ⟨m, hp.of_steps hs⟩

-- ## 5. Head reduction on `GT` and head normalisation for `S p q` targets

/-- the head step. -/
inductive GHStep : GT Nat → GT Nat → Prop
  | root (a b c : GT Nat) : GHStep (GT.S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | arg {f f' : GT Nat} (x : GT Nat) : GHStep f f' → GHStep (f ⬝ x) (f' ⬝ x)

inductive GHSteps : GT Nat → GT Nat → Prop
  | refl (t : GT Nat) : GHSteps t t
  | tail {t u v : GT Nat} : GHStep t u → GHSteps u v → GHSteps t v

theorem GHStep.step {t u : GT Nat} (h : GHStep t u) : GT.Step t u := by
  induction h with
  | root => exact .S_red _ _ _
  | arg _ _ ih => exact .appL ih

theorem GHSteps.steps {t u : GT Nat} (h : GHSteps t u) : GT.Steps t u := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail s.step ih

theorem GHSteps.trans {t u v : GT Nat} (h₁ : GHSteps t u) (h₂ : GHSteps u v) : GHSteps t v := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem GHSteps.congArg {f f' : GT Nat} (h : GHSteps f f') (x : GT Nat) : GHSteps (f ⬝ x) (f' ⬝ x) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.arg x s) ih

/-- internal parallel reduction: the head stays, each spine argument reduces in parallel. -/
inductive GParI : GT Nat → GT Nat → Prop
  | S : GParI GT.S GT.S
  | c (a : Nat) : GParI (GT.c a) (GT.c a)
  | app {t t' u u' : GT Nat} : GParI t t' → GT.Par u u' → GParI (t ⬝ u) (t' ⬝ u')

/-- Takahashi's factorisation (as kernel `Par.headSteps_parI`, here on `GT`; no K, so no K-freeness). -/
theorem par_headSteps_parI {t t' : GT Nat} (h : GT.Par t t') : ∃ m, GHSteps t m ∧ GParI m t' := by
  induction h with
  | S => exact ⟨_, .refl _, .S⟩
  | c a => exact ⟨_, .refl _, .c a⟩
  | app _ hu iht _ =>
    obtain ⟨m, hm, hi⟩ := iht
    exact ⟨_, hm.congArg _, .app hi hu⟩
  | S_red _ hg hx ihf _ _ =>
    obtain ⟨m, hm, hi⟩ := ihf
    exact ⟨_, .tail (.root _ _ _) ((hm.congArg _).congArg _), .app (.app hi hx) (.app hg hx)⟩

theorem GParI.headStep {n p : GT Nat} (h : GHStep n p) : ∀ {m : GT Nat}, GParI m n → ∃ q, GHStep m q ∧ GT.Par q p := by
  induction h with
  | root f g x =>
    intro m hm
    cases hm with
    | app h3 hx => cases h3 with
      | app h2 hg => cases h2 with
        | app h1 hf => cases h1 with
          | S => exact ⟨_, .root _ _ _, .app (.app hf hx) (.app hg hx)⟩
  | arg a _ ih =>
    intro m hm
    cases hm with
    | app hn ha =>
      obtain ⟨q, hq, hp⟩ := ih hn
      exact ⟨_, .arg _ hq, .app hp ha⟩

/-- `t` has the shape `S p q`. -/
def IsGS2 (t : GT Nat) : Prop := ∃ p q : GT Nat, t = GT.S ⬝ p ⬝ q

theorem GParI.headSteps_S2 {y y' : GT Nat} (h : GHSteps y y') (hy' : IsGS2 y') :
    ∀ {x : GT Nat}, GParI x y → ∃ x', GHSteps x x' ∧ IsGS2 x' := by
  induction h with
  | refl =>
    intro x hx
    obtain ⟨p, q, rfl⟩ := hy'
    cases hx with
    | app h2 _ => cases h2 with
      | app h1 _ => cases h1 with
        | S => exact ⟨_, .refl _, _, _, rfl⟩
  | tail s _ ih =>
    intro x hx
    obtain ⟨q, hq, hp⟩ := GParI.headStep s hx
    obtain ⟨m, hm, hi⟩ := par_headSteps_parI hp
    obtain ⟨x', hx', hs⟩ := ih hy' hi
    exact ⟨x', .tail hq (hm.trans hx'), hs⟩

/-- **Head normalisation for `S p q` targets on `GT`** [kernel; the proof of
`HeadNorm.headSteps_of_hnf` on `GT`]: if `t ⟶* S p q` then the head sequence of `t` reaches some `S p' q'`. -/
theorem headSteps_of_S2 {t w : GT Nat} (h : GT.Steps t w) (hw : IsGS2 w) : ∃ w', GHSteps t w' ∧ IsGS2 w' := by
  induction h with
  | refl => exact ⟨_, .refl _, hw⟩
  | tail s _ ih =>
    obtain ⟨u', hu', hs⟩ := ih hw
    obtain ⟨m, hm, hi⟩ := par_headSteps_parI (GT.Par.of_step s)
    obtain ⟨x', hx', hs'⟩ := GParI.headSteps_S2 hu' hs hi
    exact ⟨x', hm.trans hx', hs'⟩

/-- the paper's stopping condition implies `RStuck`. -/
theorem rstuck_of_noHead {G : GT Nat} (hn : ∀ p q : GT Nat, ¬ GHSteps G (GT.S ⬝ p ⬝ q)) : RStuck G := by
  intro p q h
  obtain ⟨w', hw', p', q', rfl⟩ := headSteps_of_S2 h ⟨p, q, rfl⟩
  exact hn p' q' hw'

theorem noHead_of_rstuck {G : GT Nat} (h : RStuck G) : ∀ p q : GT Nat, ¬ GHSteps G (GT.S ⬝ p ⬝ q) :=
  fun p q hs => h p q hs.steps

-- ## 6. The paper's path (head reduction) and C122

/-- `RootFin G b b'`: the root chain of `G b` ends with argument `b'` (R111 §3: while `G ⟶h* S p q`, replace
`(G, b)` by `(p b, q b)`; stop when `G` head-reduces to no `S p q`). -/
inductive RootFin : GT Nat → GT Nat → GT Nat → Prop
  | stop {G b : GT Nat} : (∀ p q : GT Nat, ¬ GHSteps G (GT.S ⬝ p ⬝ q)) → RootFin G b b
  | step {G b p q b' : GT Nat} : GHSteps G (GT.S ⬝ p ⬝ q) → RootFin (p ⬝ b) (q ⬝ b) b' → RootFin G b b'

/-- `HPath t n`: the paper's INF right path `t₀ = t, t_{j+1} = b_final(t_j)` reaches the atom `x` at step `n`. -/
inductive HPath : GT Nat → Nat → Prop
  | leaf : HPath xA 0
  | next {G b b' : GT Nat} {n : Nat} : RootFin G b b' → HPath b' n → HPath (G ⬝ b) (n + 1)

theorem RootFin.sound {G b b' : GT Nat} (h : RootFin G b b') : ∃ G', GT.Steps (G ⬝ b) (G' ⬝ b') ∧ RStuck G' := by
  induction h with
  | stop hn => exact ⟨_, .refl _, rstuck_of_noHead hn⟩
  | step hs _ ih =>
    obtain ⟨G', h1, h2⟩ := ih
    exact ⟨G', hs.steps.congL.trans (.tail (.S_red _ _ _) h1), h2⟩

theorem HPath.rpath {t : GT Nat} {n : Nat} (h : HPath t n) : RPath t n := by
  induction h with
  | leaf => exact .leaf (.refl _)
  | next hr _ ih =>
    obtain ⟨G', h1, h2⟩ := hr.sound
    exact .next h1 h2 ih

/-- L is well defined: the paper's path length is unique. -/
theorem HPath.unique {t : GT Nat} {n m : Nat} (h : HPath t n) (h' : HPath t m) : n = m :=
  h.rpath.unique h'.rpath

/-- **Lemma J for the paper's path** [kernel]: joinable terms have the same (relational) path length. -/
theorem HPath.of_join {t u : GT Nat} {n : Nat} (h : HPath t n) (hj : Join t u) : RPath u n :=
  h.rpath.of_join hj

/-- **C122** [conjecture, R111; checked ≤ 19 leaves]: for every closed normal K-free τ, the INF right path of `τ x`
(head-reduction definition, R111 §3) is finite. -/
def C122 : Prop := ∀ τ : Term, NormalForm τ → ∀ X : GT Nat, TwinKappa.emb τ = some X → ∃ n, HPath (X ⬝ xA) n

theorem c122R_of_c122 (h : C122) : C122R := fun τ hn X hX =>
  let ⟨n, hp⟩ := h τ hn X hX
  ⟨n, hp.rpath⟩

/-- **C121 ⟸ C122** [kernel]. -/
theorem c121_of_c122 (h : C122) : JoinRhSuf.C121 := c121_of_c122R (c122R_of_c122 h)

/-- **Under C122, rh-SUF for every free-atom twin pair** [kernel; via `JoinRhSuf.rhSuf_of_C121`]. -/
theorem rhSuf_of_C122 (h : C122) {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) : TwinFinalHit.RhSuf τ₁ τ₂ :=
  JoinRhSuf.rhSuf_of_C121 (c121_of_c122 h) ft

-- ## 7. A sound path checker (for witnesses)

/-- one head step, computably. -/
def hd1 : GT Nat → Option (GT Nat)
  | .S => none
  | .c _ => none
  | .app f x =>
    match f with
    | .app (.app .S a) b => some (.app (.app a x) (.app b x))
    | _ =>
      match hd1 f with
      | some f' => some (.app f' x)
      | none => none

theorem hd1_sound : ∀ {t u : GT Nat}, hd1 t = some u → GHStep t u := by
  intro t
  induction t with
  | S => intro u h; simp [hd1] at h
  | c _ => intro u h; simp [hd1] at h
  | app f x ihf _ =>
    intro u h
    simp only [hd1] at h
    split at h
    · cases h; exact .root _ _ _
    · split at h
      · rename_i f' hf
        cases h
        exact .arg _ (ihf hf)
      · cases h

def hnorm : Nat → GT Nat → Option (GT Nat)
  | 0, _ => none
  | k + 1, t =>
    match hd1 t with
    | some u => hnorm k u
    | none => some t

theorem hnorm_sound : ∀ (k : Nat) {t w : GT Nat}, hnorm k t = some w → GHSteps t w := by
  intro k
  induction k with
  | zero => intro t w h; simp [hnorm] at h
  | succ k ih =>
    intro t w h
    simp only [hnorm] at h
    split at h
    · rename_i u hu
      exact .tail (hd1_sound hu) (ih h)
    · cases h; exact .refl _

def isGS2 : GT Nat → Option (GT Nat × GT Nat)
  | .app (.app .S p) q => some (p, q)
  | _ => none

theorem isGS2_sound {w p q : GT Nat} (h : isGS2 w = some (p, q)) : w = GT.S ⬝ p ⬝ q := by
  unfold isGS2 at h
  split at h
  · cases h; rfl
  · cases h

def cheadB : GT Nat → Bool
  | .S => false
  | .c _ => true
  | .app f _ => cheadB f

theorem cheadB_sound : ∀ {t : GT Nat}, cheadB t = true → CHead t
  | .S, h => by simp [cheadB] at h
  | .c a, _ => .c a
  | .app f _, h => .app _ (cheadB_sound (t := f) h)

def rstuckB (t : GT Nat) : Bool :=
  match t with
  | .S => true
  | .app .S _ => true
  | _ => cheadB t

theorem rstuckB_sound {t : GT Nat} (h : rstuckB t = true) : RStuck t := by
  unfold rstuckB at h
  split at h
  · exact rstuck_S
  · exact rstuck_Sa _
  · exact (cheadB_sound h).rstuck

def rootRun : Nat → GT Nat → GT Nat → Option (GT Nat)
  | 0, _, _ => none
  | k + 1, G, b =>
    match hnorm k G with
    | none => none
    | some w =>
      match isGS2 w with
      | some (p, q) => rootRun k (p ⬝ b) (q ⬝ b)
      | none => if rstuckB w then some b else none

theorem rootRun_sound : ∀ (k : Nat) {G b b' : GT Nat}, rootRun k G b = some b' → RootFin G b b' := by
  intro k
  induction k with
  | zero => intro G b b' h; simp [rootRun] at h
  | succ k ih =>
    intro G b b' h
    simp only [rootRun] at h
    split at h
    · cases h
    · rename_i w hw
      have hGw := hnorm_sound k hw
      split at h
      · rename_i p q hpq
        rw [isGS2_sound hpq] at hGw
        exact .step hGw (ih h)
      · split at h
        · rename_i hs
          cases h
          exact .stop (noHead_of_rstuck (RStuck.of_steps hGw.steps (rstuckB_sound hs)))
        · cases h

def pathRun : Nat → GT Nat → Option Nat
  | 0, _ => none
  | k + 1, t =>
    match t with
    | .c a => if a = 1 then some 0 else none
    | .app G b =>
      match rootRun k G b with
      | some b' => (pathRun k b').map (· + 1)
      | none => none
    | .S => none

theorem pathRun_sound : ∀ (k : Nat) {t : GT Nat} {n : Nat}, pathRun k t = some n → HPath t n := by
  intro k
  induction k with
  | zero => intro t n h; simp [pathRun] at h
  | succ k ih =>
    intro t n h
    simp only [pathRun] at h
    split at h
    · split at h
      · rename_i e
        subst e
        cases h
        exact .leaf
      · cases h
    · split at h
      · rename_i b' hb
        cases hp : pathRun k b' with
        | none => rw [hp] at h; cases h
        | some m =>
          rw [hp] at h
          cases h
          exact .next (rootRun_sound k hb) (ih hp)
      · cases h
    · cases h

-- ## 8. Witnesses (non-vacuity)

/-- the `GT` copy of a term (`S` if the term contains `K`; only used on K-free terms). -/
def g (τ : Term) : GT Nat := (TwinKappa.emb τ).getD GT.S

def tSSS : Term := app (app S S) S
/-- P1a = `S (S (S S) S) (S S S)`: a k = 1 chain extension of `S S S` with an R-type layer (R111 §3). -/
def tP1a : Term := app (app S (app (app S (app S S)) S)) tSSS

theorem emb_SSS : TwinKappa.emb tSSS = some (g tSSS) := by decide
theorem emb_P1a : TwinKappa.emb tP1a = some (g tP1a) := by decide

/-- `RPath` / `HPath` are inhabited: `S S S x` has path length 2. -/
theorem hpath_SSS : HPath (g tSSS ⬝ xA) 2 := pathRun_sound 20 (by decide)
theorem rpath_SSS : RPath (g tSSS ⬝ xA) 2 := hpath_SSS.rpath

/-- P1a x has path length 6 = 4 + L(S S S x) (R111 worked example). -/
theorem hpath_P1a : HPath (g tP1a ⬝ xA) 6 := pathRun_sound 60 (by decide)

theorem sabExt_P1a : JoinRhSuf.SabExt tSSS tP1a := .base _ _
theorem gchain_P1a : GChain (g tSSS) (g tP1a) := gchain_of_sabExt sabExt_P1a emb_SSS emb_P1a

/-- Theorem A's hypotheses are met at (S S S, P1a), and its conclusion holds there. -/
theorem theoremA_P1a : ¬ Join (g tSSS ⬝ xA) (g tP1a ⬝ xA) := theoremA gchain_P1a rpath_SSS

/-- the RStuck hypothesis is inhabited (by S, by `x`). -/
theorem rstuck_inhabited : RStuck GT.S ∧ RStuck xA := ⟨rstuck_S, (CHead.c 1).rstuck⟩

/-- C122's instance at a given closed term, from a certified path. -/
theorem c122_at {τ : Term} {Y : GT Nat} (he : TwinKappa.emb τ = some Y) {n : Nat} (hp : HPath (Y ⬝ xA) n) :
    ∀ X : GT Nat, TwinKappa.emb τ = some X → ∃ n, HPath (X ⬝ xA) n := by
  intro X hx
  rw [he, Option.some.injEq] at hx
  subst hx
  exact ⟨n, hp⟩

def p1₁ : Term := TwinSchemas.Θ₁ S S
def p1₂ : Term := TwinSchemas.Θ₂ S S
def q1₁ : Term := TwinSchemas.Θ₁ JoinRhSuf.r109X₀ S
def q1₂ : Term := TwinSchemas.Θ₂ JoinRhSuf.r109X₀ S

theorem emb_p1₁ : TwinKappa.emb p1₁ = some (g p1₁) := by decide
theorem emb_p1₂ : TwinKappa.emb p1₂ = some (g p1₂) := by decide
theorem emb_q1₁ : TwinKappa.emb q1₁ = some (g q1₁) := by decide
theorem emb_q1₂ : TwinKappa.emb q1₂ = some (g q1₂) := by decide

/-- P1 sides: L = 6 / 6 (R111 positive control). -/
theorem hpath_p1 : HPath (g p1₁ ⬝ xA) 6 ∧ HPath (g p1₂ ⬝ xA) 6 :=
  ⟨pathRun_sound 80 (by decide), pathRun_sound 80 (by decide)⟩

/-- Q1 sides: L = 8 / 8 (R111 positive control). -/
theorem hpath_q1 : HPath (g q1₁ ⬝ xA) 8 ∧ HPath (g q1₂ ⬝ xA) 8 :=
  ⟨pathRun_sound 120 (by decide), pathRun_sound 120 (by decide)⟩

/-- C122 holds at both sides of P1 and Q1 (its hypothesis is consistent with the known joinable pairs). -/
theorem c122_at_p1_q1 :
    (∀ X, TwinKappa.emb p1₁ = some X → ∃ n, HPath (X ⬝ xA) n) ∧
    (∀ X, TwinKappa.emb p1₂ = some X → ∃ n, HPath (X ⬝ xA) n) ∧
    (∀ X, TwinKappa.emb q1₁ = some X → ∃ n, HPath (X ⬝ xA) n) ∧
    (∀ X, TwinKappa.emb q1₂ = some X → ∃ n, HPath (X ⬝ xA) n) :=
  ⟨c122_at emb_p1₁ hpath_p1.1, c122_at emb_p1₂ hpath_p1.2, c122_at emb_q1₁ hpath_q1.1, c122_at emb_q1₂ hpath_q1.2⟩

/-- C122's quantifier ranges over the lower sides of `FreeTwin` pairs: P1 and Q1 are `FreeTwin` (kernel). -/
theorem freeTwin_witnesses : TwinEQ.FreeTwin p1₁ p1₂ ∧ TwinEQ.FreeTwin q1₁ q1₂ :=
  ⟨JoinRhSuf.p1_freeTwin, JoinRhSuf.q1_freeTwin⟩

end RightPath
