import CombinatorCalculusPlayground.Universality.TwinKappa

/-!
# Stage 564: shared definitions of the arity-collapse (AR) chain

The AR chain (R88–R91; `docs/rta97-r88-ar-c90-2026-12-20.md` … `docs/rta97-r91-c101-2026-12-20.md`) works over
`C45.GT` (S-terms with inert atoms `c a`; no K). The twin notions are the library's transcriptions of R56
(`TwinKappa.Free`): `Join` (common reduct), `TwinAt n` (the copies applied to the atoms `c 1, …, c n` join),
`Normal`, `R56Twin`, `R56Rel`, `R56Reducible`. This module holds the definitions and lemmas that the prototypes
(Stages 560–563) had copied into each file:

* `cnt b t` (occurrences of the atom `b`), non-erasure (`Steps.cnt_le`; a count of 0 stays 0, `Steps.cnt_zero`);
* the root splits of a reduction of `M ⬝ c b` (`steps_app_cases`) and of `F ⬝ X` (`steps_split`); reducts of
  `S u v` (`steps_S2'`);
* **Lemma η** (`eta`, R88): if `b` does not occur in `M₁`, `M₂` and `M₁ b`, `M₂ b` join, then `M₁`, `M₂` join or
  both reach 2-argument S-hnfs;
* `Cl` (closed = atom-free) and `sz`;
* the bridge from K-free `Term`s: `toGT` (K ↦ S; used on K-free terms only), `ev_toGT`, `map_toGT`, `cnt_toGT`,
  `join_inst`, `ev_join`.
-/

namespace ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

/-! ## Counting an atom; non-erasure -/

/-- occurrences of the atom `b`. -/
def cnt [DecidableEq α] (b : α) : GT α → Nat
  | .S => 0
  | .c a => if a = b then 1 else 0
  | .app f x => cnt b f + cnt b x

theorem Step.cnt_le [DecidableEq α] {b : α} {t u : GT α} (h : GT.Step t u) : cnt b t ≤ cnt b u := by
  induction h with
  | S_red x y z => simp only [cnt]; omega
  | appL _ ih => simp only [cnt]; omega
  | appR _ ih => simp only [cnt]; omega

theorem Step.cnt_zero [DecidableEq α] {b : α} {t u : GT α} (h : GT.Step t u) (h0 : cnt b t = 0) : cnt b u = 0 := by
  induction h with
  | S_red x y z => simp only [cnt] at h0 ⊢; omega
  | appL _ ih => simp only [cnt] at h0 ⊢; have := ih (by omega); omega
  | appR _ ih => simp only [cnt] at h0 ⊢; have := ih (by omega); omega

theorem Steps.cnt_le [DecidableEq α] {b : α} {t u : GT α} (h : GT.Steps t u) : cnt b t ≤ cnt b u := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans (Step.cnt_le s) ih

theorem Steps.cnt_zero [DecidableEq α] {b : α} {t u : GT α} (h : GT.Steps t u) (h0 : cnt b t = 0) : cnt b u = 0 := by
  induction h with
  | refl => exact h0
  | tail s _ ih => exact ih (Step.cnt_zero s h0)

/-! ## Root splits -/

/-- a reduction of `M b` (b an atom) never contracts the root, or passes through a root contraction of `S p q b`. -/
theorem steps_app_cases {b : α} {N : GT α} : ∀ {M : GT α}, GT.Steps (M ⬝ c b) N →
    (∃ M', GT.Steps M M' ∧ N = M' ⬝ c b) ∨
    (∃ p q, GT.Steps M (S ⬝ p ⬝ q) ∧ GT.Steps (p ⬝ c b ⬝ (q ⬝ c b)) N) := by
  intro M h
  generalize hT : M ⬝ c b = T at h
  induction h generalizing M with
  | refl => subst hT; exact Or.inl ⟨M, GT.Steps.refl _, rfl⟩
  | tail s rest ih =>
    subst hT
    cases s with
    | S_red x y z => exact Or.inr ⟨x, y, GT.Steps.refl _, rest⟩
    | appL s' =>
      rcases ih rfl with ⟨M', h1, h2⟩ | ⟨p, q, h1, h2⟩
      · exact Or.inl ⟨M', GT.Steps.tail s' h1, h2⟩
      · exact Or.inr ⟨p, q, GT.Steps.tail s' h1, h2⟩
    | appR s' => cases s'

/-- the root split of a reduction of `F ⬝ X`. -/
theorem steps_split {N : GT α} : ∀ {F X : GT α}, GT.Steps (F ⬝ X) N →
    (∃ F' X', GT.Steps F F' ∧ GT.Steps X X' ∧ N = F' ⬝ X') ∨
    (∃ u v X', GT.Steps F (S ⬝ u ⬝ v) ∧ GT.Steps X X' ∧ GT.Steps (u ⬝ X' ⬝ (v ⬝ X')) N) := by
  intro F X h
  generalize hT : F ⬝ X = T at h
  induction h generalizing F X with
  | refl => subst hT; exact Or.inl ⟨F, X, .refl _, .refl _, rfl⟩
  | tail s rest ih =>
    subst hT
    cases s with
    | S_red u v z' => exact Or.inr ⟨u, v, _, .refl _, .refl _, rest⟩
    | appL s' =>
      rcases ih rfl with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', h1, h2, h3⟩
      · exact Or.inl ⟨F', X', .tail s' h1, h2, e⟩
      · exact Or.inr ⟨u, v, X', .tail s' h1, h2, h3⟩
    | appR s' =>
      rcases ih rfl with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', h1, h2, h3⟩
      · exact Or.inl ⟨F', X', h1, .tail s' h2, e⟩
      · exact Or.inr ⟨u, v, X', h1, .tail s' h2, h3⟩

/-- reducts of `S u v` are `S u' v'` with `u ⟶* u'`, `v ⟶* v'`. -/
theorem steps_S2' {u v N : GT α} (h : GT.Steps (S ⬝ u ⬝ v) N) :
    ∃ u' v', GT.Steps u u' ∧ GT.Steps v v' ∧ N = S ⬝ u' ⬝ v' := by
  generalize hT : S ⬝ u ⬝ v = T at h
  induction h generalizing u v with
  | refl => exact ⟨u, v, .refl _, .refl _, hT.symm⟩
  | tail s _ ih =>
    subst hT
    cases s with
    | appL s' =>
      cases s' with
      | appL s'' => cases s''
      | appR s'' =>
        obtain ⟨u', v', h1, h2, e⟩ := ih rfl
        exact ⟨u', v', .tail s'' h1, h2, e⟩
    | appR s' =>
      obtain ⟨u', v', h1, h2, e⟩ := ih rfl
      exact ⟨u', v', h1, .tail s' h2, e⟩

theorem steps_S2 {u v N : GT α} (h : GT.Steps (S ⬝ u ⬝ v) N) : ∃ u' v', N = S ⬝ u' ⬝ v' :=
  let ⟨u', v', _, _, e⟩ := steps_S2' h
  ⟨u', v', e⟩

/-- the root-contracting branch has at least two occurrences of `b`. -/
theorem two_le [DecidableEq α] {b : α} {p q N : GT α} (h : GT.Steps (p ⬝ c b ⬝ (q ⬝ c b)) N) : 2 ≤ cnt b N := by
  have := Steps.cnt_le (b := b) h
  simp only [cnt, ↓reduceIte] at this
  omega

/-! ## Lemma η -/

/-- **Lemma η** (R88) [kernel]: for an atom `b` absent from `M₁`, `M₂`, if `M₁ b`, `M₂ b` join then `M₁`, `M₂` join,
or both reach 2-argument S-hnfs `S pᵢ qᵢ` with `p₁ b (q₁ b)`, `p₂ b (q₂ b)` joining. -/
theorem eta [DecidableEq α] {b : α} {M₁ M₂ : GT α} (h₁ : cnt b M₁ = 0) (h₂ : cnt b M₂ = 0)
    (h : Join (M₁ ⬝ c b) (M₂ ⬝ c b)) :
    Join M₁ M₂ ∨ ∃ p₁ q₁ p₂ q₂, GT.Steps M₁ (S ⬝ p₁ ⬝ q₁) ∧ GT.Steps M₂ (S ⬝ p₂ ⬝ q₂) ∧
      Join (p₁ ⬝ c b ⬝ (q₁ ⬝ c b)) (p₂ ⬝ c b ⬝ (q₂ ⬝ c b)) := by
  obtain ⟨w, s₁, s₂⟩ := h
  rcases steps_app_cases s₁ with ⟨M₁', a₁, e₁⟩ | ⟨p₁, q₁, a₁, r₁⟩ <;>
    rcases steps_app_cases s₂ with ⟨M₂', a₂, e₂⟩ | ⟨p₂, q₂, a₂, r₂⟩
  · rw [e₁] at e₂
    injection e₂ with e _
    exact Or.inl ⟨M₁', a₁, e ▸ a₂⟩
  · exfalso
    have z := Steps.cnt_zero a₁ h₁
    have := two_le r₂
    rw [e₁] at this
    simp only [cnt, ↓reduceIte] at this
    omega
  · exfalso
    have z := Steps.cnt_zero a₂ h₂
    have := two_le r₁
    rw [e₂] at this
    simp only [cnt, ↓reduceIte] at this
    omega
  · exact Or.inr ⟨p₁, q₁, p₂, q₂, a₁, a₂, w, r₁, r₂⟩

/-! ## Joinability -/

/-- joinability is invariant under reducing one side (confluence). -/
theorem join_of_steps_left {t t' u : GT α} (h : GT.Steps t t') : Join t u ↔ Join t' u := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    obtain ⟨z, hz₁, hz₂⟩ := GT.Steps.confluence h h₁
    exact ⟨z, hz₁, h₂.trans hz₂⟩
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨w, h.trans h₁, h₂⟩

theorem join_comm {t u : GT α} : Join t u ↔ Join u t :=
  ⟨fun ⟨w, h₁, h₂⟩ => ⟨w, h₂, h₁⟩, fun ⟨w, h₁, h₂⟩ => ⟨w, h₂, h₁⟩⟩

theorem join_symm {t u : GT α} : Join t u → Join u t := join_comm.mp

/-! ## Spines -/

/-- `t r₁ … rₖ`. -/
def apps (t : GT α) : List (GT α) → GT α
  | [] => t
  | r :: rs => apps (t ⬝ r) rs

theorem Steps.apps {t t' : GT α} (h : GT.Steps t t') : ∀ L, GT.Steps (apps t L) (apps t' L)
  | [] => h
  | _ :: rs => Steps.apps h.congL rs

/-! ## Closed terms -/

/-- closed (atom-free) terms. -/
def Cl : GT α → Prop
  | .S => True
  | .c _ => False
  | .app f x => Cl f ∧ Cl x

/-- leaves. -/
def sz : GT α → Nat
  | .S => 1
  | .c _ => 1
  | .app f x => sz f + sz x

theorem sz_pos : ∀ t : GT α, 0 < sz t
  | .S => Nat.one_pos
  | .c _ => Nat.one_pos
  | .app f _ => Nat.lt_of_lt_of_le (sz_pos f) (Nat.le_add_right _ _)

theorem cnt_Cl [DecidableEq α] {b : α} : ∀ {t : GT α}, Cl t → cnt b t = 0
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [cnt, cnt_Cl h.1, cnt_Cl h.2]

/-! ## From K-free `Term`s to `GT` and back -/

/-- the `GT` copy of a term (K is sent to S; only used on K-free terms). -/
def toGT : Term → GT α
  | .S => .S
  | .K => .S
  | .app f x => toGT f ⬝ toGT x

theorem ev_toGT : ∀ {t : Term}, KFree t → TwinKappa.ev (toGT t) = t
  | .S, _ => rfl
  | .app f x, h => by
    cases h with
    | app hf hx => simp only [toGT, TwinKappa.ev]; rw [ev_toGT hf, ev_toGT hx]

theorem map_toGT {β : Type} (φ : α → β) : ∀ t : Term, (toGT t : GT α).map φ = toGT t
  | .S => rfl
  | .K => rfl
  | .app f x => by simp only [toGT, GT.map]; rw [map_toGT φ f, map_toGT φ x]

theorem cnt_toGT [DecidableEq α] (b : α) : ∀ t : Term, cnt b (toGT t : GT α) = 0
  | .S => rfl
  | .K => rfl
  | .app f x => by simp only [toGT, cnt]; rw [cnt_toGT b f, cnt_toGT b x]

theorem Cl_toGT : ∀ t : Term, Cl (toGT t : GT α)
  | .S => trivial
  | .K => trivial
  | .app f x => ⟨Cl_toGT f, Cl_toGT x⟩

/-- renaming the free atoms 1, 2 to the opaque constants `v`, `w`. -/
def ren91 (v w : Term) : Nat → Term := fun n => if n = 1 then v else w

theorem join_inst {x y : Term} (h : TwinAt 2 (toGT x) (toGT y)) (v w : Term) :
    Join (toGT x ⬝ c v ⬝ c w : GT Term) (toGT y ⬝ c v ⬝ c w) := by
  obtain ⟨z, h₁, h₂⟩ := h
  have e : ∀ t : Term, (appN (toGT t) 2).map (ren91 v w) = toGT t ⬝ c v ⬝ c w := by
    intro t
    simp only [appN, GT.map, ren91, map_toGT]
    rfl
  exact ⟨z.map (ren91 v w), e x ▸ GT.Steps.map _ h₁, e y ▸ GT.Steps.map _ h₂⟩

/-- K-free `Term` steps are `GT` steps of the copies. -/
theorem toGT_step {t u : Term} (hk : KFree t) (h : t ⟶ u) : GT.Step (toGT t : GT α) (toGT u) := by
  induction h with
  | K_red x y => cases hk with | app h _ => cases h with | app h' _ => cases h'
  | S_red f g x => exact .S_red _ _ _
  | appL _ ih => cases hk with | app hf _ => exact .appL (ih hf)
  | appR _ ih => cases hk with | app _ hx => exact .appR (ih hx)

theorem toGT_steps {t u : Term} (hk : KFree t) (h : t ⟶* u) : GT.Steps (toGT t : GT α) (toGT u) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (toGT_step hk s) (ih (hk.of_step s))

theorem ev_join {t u : GT Term} (h : Join t u) : Joinable (TwinKappa.ev t) (TwinKappa.ev u) := by
  obtain ⟨w, h₁, h₂⟩ := h
  exact ⟨_, TwinKappa.ev_steps h₁, TwinKappa.ev_steps h₂⟩

end ARBase
