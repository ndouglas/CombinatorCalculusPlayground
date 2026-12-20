import CombinatorCalculusPlayground.Universality.ARConserv
import CombinatorCalculusPlayground.Universality.ARArity
import CombinatorCalculusPlayground.Universality.AREta
import CombinatorCalculusPlayground.Universality.ARPeelA
import CombinatorCalculusPlayground.Universality.ARCell1
import CombinatorCalculusPlayground.Universality.ARCellSxy
import CombinatorCalculusPlayground.Universality.ARProp1
import CombinatorCalculusPlayground.Universality.ARProp3

/-!
# Stage 564: arity collapse (AR), AR₀ and C100 assembled — modulo conservation, and outright

The statements are R56's / R58's, over `C45.GT Nat` with the library's transcriptions (`TwinKappa.Free.R56Twin`,
`R56Rel`, `R56Reducible`) and R91's Proposition 1 (`R91P1.Twin1`, `ARRel`, `AR`, `AR0`):
* **AR** (R58 §0 (S3), "arity collapse"): every closed free-atom twin pair (normal, distinct, a common normal form
  after some number n of free atoms) is a multi-hole substitution `C[ρ⃗¹], C[ρ⃗²]` (`C` over `{S, □}`, `C = □` allowed)
  of irreducible arity-1 twin pairs (`R91P1.ARRel`).
* **AR₀**: every closed irreducible free-atom twin pair is an arity-1 twin pair (`R91P1.AR0`).
* **C100** (R88): every closed free-atom twin pair strict at arity 2 (a common normal form at arity 2, none at
  arity 1) has shape `(S x₁, S x₂)` or `(S S X₁, S S X₂)` (`PeelShape`).

Results (all [kernel]):
* `ar0_of_conservation : Conservation → AR0`, `c100_of_conservation : Conservation → C100`,
  `ar_of_conservation : Conservation → ARnn` where `ARnn` is AR with `¬¬` on each pair's conclusion: R91 Prop 1's
  (⇐) splits on "R56-reducible or not", which is not known to be decidable (not decided here); classically
  `ARnn ↔ AR`, and constructively `ar_of_dec : AR0 → (∀ x y, R56Reducible x y ∨ ¬ R56Reducible x y) → AR` isolates exactly that step;
* with `ARConserv.conservation`: **`ar0 : AR0`, `c100 : C100`, `ar : ARnn`** outright, and `ar_of_em`.

Glue (R91 §6 remaining work): (a) the GT ↔ Term normal-form link (`ofGT`, `link`: a closed normal `GT` side is the
`toGT` copy of a K-free normal `Term`, so `R91AE.collapse` and the state cells apply); (b) the shape dispatch
(`dispatch`: a closed normal distinct pair, twins at arity 2 with both sides in the η-case at arity 2, is `¬¬`-twin at
arity 1 or of peel shape — side `S` has no η-case; (Sx, SSX), (SSX, Sxy) by the state cells `R91AE.strict_not_*`;
(Sx, Sxy) by Theorem 1 `R89C1.cell1_normal`; (Sxy, Sxy) by `ARCell.cellSxy`); (c) the peels: a peel-shape pair with a
common normal form at arity 2 is R56-reducible (`reducible_of_peel`, by Lemma A `R88PeelA` and Lemma B `R88Eta` read
on normal forms; no conservation needed there). Conservation is used only to get normal forms at arities 1, 2 from
one at arity N ≥ 2 (`sn_appN`, subterms of an SN term are SN) and to decide "twin at arity 1" (`twin_dec`), which turns
the cell's `¬¬` into a twin.
Witnesses at the use sites: `ofGT_link_inst`, `dispatch_inst` (S κᵢ), `peel_inst`, `c100_inst`, `ar0_inst` (κ),
`ar_inst`. Branch coverage (review n2): `ar0_inst2` (κ at arity 2: `ar0`'s collapse branch), `dispatch_inst_sxy`,
`sxy_path_inst` (S (S S) κᵢ: collapse → dispatch → `cellSxy` → `twin_dec`), `cellSxy_joint` (all of `cellSxy`'s
hypotheses at one pair); the branches with no instance, and why, are listed at "Branch coverage" below.
-/

namespace ARCollapse
open ARBase ARConserv
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal R56Twin R56Rel R56Reducible)

local infixl:100 " ⬝ " => C45.GT.app

/-! ## (a) GT ↔ Term: closed normal sides are copies of K-free normal terms -/

/-- the `Term` read of an S-term with atoms (atoms ↦ S; used on closed terms only). -/
def ofGT : GT Nat → Term
  | .S => .S
  | .c _ => .S
  | .app f x => .app (ofGT f) (ofGT x)

theorem kfree_ofGT : ∀ t : GT Nat, KFree (ofGT t)
  | .S => KFree.S
  | .c _ => KFree.S
  | .app f x => KFree.app (kfree_ofGT f) (kfree_ofGT x)

theorem toGT_ofGT : ∀ {t : GT Nat}, Cl t → (toGT (ofGT t) : GT Nat) = t
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [ofGT, toGT, toGT_ofGT h.1, toGT_ofGT h.2]

theorem normalForm_ofGT {t : GT Nat} (hc : Cl t) (hn : Normal t) : NormalForm (ofGT t) := by
  rintro ⟨u, h⟩
  have s := toGT_step (α := Nat) (kfree_ofGT t) h
  rw [toGT_ofGT hc] at s
  exact hn _ s

/-- **the GT ↔ Term normal-form link** (R91 §3, remaining work (2)): a closed normal `GT` side is the `toGT` copy of
a K-free normal `Term`. -/
theorem link {x : GT Nat} (hc : Cl x) (hn : Normal x) : ∃ τ, KFree τ ∧ (toGT τ : GT Nat) = x ∧ NormalForm τ :=
  ⟨ofGT x, kfree_ofGT x, toGT_ofGT hc, normalForm_ofGT hc hn⟩

theorem ofGT_link_inst : ∃ τ, KFree τ ∧ (toGT τ : GT Nat) = S ⬝ (S ⬝ S) ∧ NormalForm τ :=
  link ⟨trivial, trivial, trivial⟩ (TwinKappa.Free.nf_SA (TwinKappa.Free.nf_SA TwinKappa.Free.nf_S))

theorem ofGT_ne {x y : GT Nat} (hx : Cl x) (hy : Cl y) (hne : x ≠ y) : ofGT x ≠ ofGT y := fun e => by
  apply hne; rw [← toGT_ofGT hx, ← toGT_ofGT hy, e]

theorem twin_conv {n : Nat} {x y : GT Nat} (hx : Cl x) (hy : Cl y) (h : TwinAt n x y) :
    TwinAt n (toGT (ofGT x)) (toGT (ofGT y)) := by
  rw [toGT_ofGT hx, toGT_ofGT hy]; exact h

theorem twin_conv' {n : Nat} {x y : GT Nat} (hx : Cl x) (hy : Cl y) (h : TwinAt n (toGT (ofGT x)) (toGT (ofGT y))) :
    TwinAt n x y := by
  rw [toGT_ofGT hx, toGT_ofGT hy] at h; exact h

/-! ## Normal terms, shapes -/

theorem normal_appL {f x : GT Nat} (h : Normal (f ⬝ x)) : Normal f := fun _ s => h _ (.appL s)
theorem normal_appR {f x : GT Nat} (h : Normal (f ⬝ x)) : Normal x := fun _ s => h _ (.appR s)

/-- closed normal terms are `S`, `S a` or `S a b`. -/
theorem shape : ∀ {x : GT Nat}, Cl x → Normal x → x = S ∨ (∃ a, x = S ⬝ a) ∨ ∃ a b, x = S ⬝ a ⬝ b
  | .S, _, _ => .inl rfl
  | .c _, h, _ => h.elim
  | .app f a, h, hn => by
    rcases shape h.1 (normal_appL hn) with rfl | ⟨b, rfl⟩ | ⟨b, d, rfl⟩
    · exact .inr (.inl ⟨a, rfl⟩)
    · exact .inr (.inr ⟨b, a, rfl⟩)
    · exact (hn _ (.S_red b d a)).elim

/-- the four classes of R88 Corollary 5: `S`, `S x`, `S S X`, `S x y` with `x ≠ S`. -/
theorem classify {x : GT Nat} (hc : Cl x) (hn : Normal x) :
    x = S ∨ (∃ a, x = S ⬝ a) ∨ (∃ X, x = S ⬝ S ⬝ X) ∨ ∃ a b, x = S ⬝ a ⬝ b ∧ a ≠ S := by
  rcases shape hc hn with h | h | ⟨a, b, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases Decidable.em (a = S) with rfl | ha
    · exact .inr (.inr (.inl ⟨b, rfl⟩))
    · exact .inr (.inr (.inr ⟨a, b, rfl, ha⟩))

/-- the η-case at arity 2 for one side: `x c₁ ⟶* S p q`. -/
def E1 (x : GT Nat) : Prop := ∃ p q, GT.Steps (x ⬝ c 1) (S ⬝ p ⬝ q)

theorem not_E1_S : ¬ E1 S := by
  rintro ⟨p, q, h⟩
  have e := (TwinKappa.Free.nf_SA (TwinKappa.Free.nf_c 1)).steps_eq h
  cases e

theorem eta_conv {x y : GT Nat} (hx : Cl x) (hy : Cl y) (e₁ : E1 x) (e₂ : E1 y) :
    R91AE.EtaHnf 1 (ofGT x) (ofGT y) := by
  refine ⟨?_, ?_⟩
  · rw [toGT_ofGT hx]; exact e₁
  · rw [toGT_ofGT hy]; exact e₂

/-! ## (b) the shape dispatch -/

/-- the peel shapes of C100: `(S x₁, S x₂)` or `(S S X₁, S S X₂)`. -/
def PeelShape (x y : GT Nat) : Prop :=
  (∃ a b, x = S ⬝ a ∧ y = S ⬝ b) ∨ (∃ a b, x = S ⬝ S ⬝ a ∧ y = S ⬝ S ⬝ b)

theorem sx_ssx {a X : GT Nat} (ha : Cl (S ⬝ a)) (hX : Cl (S ⬝ S ⬝ X)) (na : Normal (S ⬝ a))
    (nX : Normal (S ⬝ S ⬝ X)) (h2 : TwinAt 2 (S ⬝ a) (S ⬝ S ⬝ X)) (e₁ : E1 (S ⬝ a)) (e₂ : E1 (S ⬝ S ⬝ X)) :
    False :=
  R91AE.strict_not_Sx_SSX (kfree_ofGT a) (kfree_ofGT X) (normalForm_ofGT ha na) (normalForm_ofGT hX nX) (n := 1)
    (twin_conv ha hX h2) (eta_conv ha hX e₁ e₂) (Nat.le_refl 1)

theorem ssx_sxy {X a b : GT Nat} (hX : Cl (S ⬝ S ⬝ X)) (hab : Cl (S ⬝ a ⬝ b)) (ha : a ≠ S)
    (nX : Normal (S ⬝ S ⬝ X)) (nab : Normal (S ⬝ a ⬝ b)) (h2 : TwinAt 2 (S ⬝ S ⬝ X) (S ⬝ a ⬝ b))
    (e₁ : E1 (S ⬝ S ⬝ X)) (e₂ : E1 (S ⬝ a ⬝ b)) : False :=
  R91AE.strict_not_SSX_Sxy (kfree_ofGT X) (kfree_ofGT a) (kfree_ofGT b)
    (fun e => ha (by rw [← toGT_ofGT hab.1.2, e]; rfl)) (normalForm_ofGT hX nX) (normalForm_ofGT hab nab) (n := 1)
    (twin_conv hX hab h2) (eta_conv hX hab e₁ e₂) (Nat.le_refl 1)

theorem twin_symm {n : Nat} {x y : GT Nat} (h : TwinAt n x y) : TwinAt n y x := join_symm h

/-- **the shape dispatch** [kernel]: a closed normal distinct pair, twins at arity 2 with both sides in the η-case
at arity 2, is `¬¬`-twin at arity 1 or of peel shape. -/
theorem dispatch {x y : GT Nat} (hx : Cl x) (hy : Cl y) (nx : Normal x) (ny : Normal y) (hne : x ≠ y)
    (h2 : TwinAt 2 x y) (e₁ : E1 x) (e₂ : E1 y) : ¬¬ TwinAt 1 x y ∨ PeelShape x y := by
  rcases classify hx nx with rfl | ⟨a, rfl⟩ | ⟨X, rfl⟩ | ⟨a, b, rfl, ha⟩ <;>
    rcases classify hy ny with rfl | ⟨a', rfl⟩ | ⟨X', rfl⟩ | ⟨a', b', rfl, ha'⟩
  all_goals first
    | exact absurd e₁ not_E1_S
    | exact absurd e₂ not_E1_S
    | skip
  · exact .inr (.inl ⟨a, a', rfl, rfl⟩)
  · exact (sx_ssx hx hy nx ny h2 e₁ e₂).elim
  · exact (R89C1.cell1_normal hx.2 hy.1.2 (normal_appR (normal_appL ny)) ha' 2 h2).elim
  · exact (sx_ssx hy hx ny nx (twin_symm h2) e₂ e₁).elim
  · exact .inr (.inr ⟨X, X', rfl, rfl⟩)
  · exact (ssx_sxy hx hy ha' nx ny h2 e₁ e₂).elim
  · exact (R89C1.cell1_normal hy.2 hx.1.2 (normal_appR (normal_appL nx)) ha 2 (twin_symm h2)).elim
  · exact (ssx_sxy hy hx ha ny nx (twin_symm h2) e₂ e₁).elim
  · exact .inl (ARCell.cellSxy hx.1.2 hx.2 hy.1.2 hy.2 ha ha' hne h2 e₁ e₂)

/-- the collapse (`R91AE.collapse`) at the `GT` level. -/
theorem collapseGT {x y : GT Nat} (hx : Cl x) (hy : Cl y) (nx : Normal x) (ny : Normal y) (hne : x ≠ y) (N : Nat)
    (h : TwinAt N x y) : TwinAt 1 x y ∨ (TwinAt 2 x y ∧ E1 x ∧ E1 y) := by
  rcases R91AE.collapse (kfree_ofGT x) (kfree_ofGT y) (normalForm_ofGT hx nx) (normalForm_ofGT hy ny)
    (ofGT_ne hx hy hne) N (twin_conv hx hy h) with h1 | ⟨h2, ⟨p, q, e₁⟩, ⟨p', q', e₂⟩⟩
  · exact .inl (twin_conv' hx hy h1)
  · rw [toGT_ofGT hx] at e₁
    rw [toGT_ofGT hy] at e₂
    exact .inr ⟨twin_conv' hx hy h2, ⟨p, q, e₁⟩, ⟨p', q', e₂⟩⟩

/-- dispatch input from the η-split at arity 2. -/
theorem eta2GT {x y : GT Nat} (hx : Cl x) (hy : Cl y) (h : TwinAt 2 x y) : TwinAt 1 x y ∨ (E1 x ∧ E1 y) := by
  rcases R91AE.eta_split (n := 1) (twin_conv hx hy h) with h1 | ⟨⟨p, q, e₁⟩, ⟨p', q', e₂⟩⟩
  · exact .inl (twin_conv' hx hy h1)
  · rw [toGT_ofGT hx] at e₁
    rw [toGT_ofGT hy] at e₂
    exact .inr ⟨⟨p, q, e₁⟩, ⟨p', q', e₂⟩⟩

/-! ## (c) the peels, read on normal forms -/

/-- a common normal form after `n` free atoms. -/
def NfTwinAt (n : Nat) (x y : GT Nat) : Prop := ∃ w, Normal w ∧ GT.Steps (appN x n) w ∧ GT.Steps (appN y n) w

theorem noOne_Cl : ∀ {t : GT Nat}, Cl t → R88PeelA.noOne t = true
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [R88PeelA.noOne, noOne_Cl h.1, noOne_Cl h.2, Bool.and_self]

theorem noThree_Cl : ∀ {t : GT Nat}, Cl t → R88PeelA.noThree t = true
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [R88PeelA.noThree, noThree_Cl h.1, noThree_Cl h.2, Bool.and_self]

theorem map_Cl {φ : Nat → Nat} : ∀ {t : GT Nat}, Cl t → t.map φ = t
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [GT.map, map_Cl h.1, map_Cl h.2]

theorem normal_map {φ : Nat → Nat} {t : GT Nat} (h : Normal t) : Normal (t.map φ) := fun _ s => by
  obtain ⟨u, s', _⟩ := GT.Step.lift s
  exact h _ s'

/-- **Lemma A on normal forms**: a common normal form of `S aᵢ c₁ c₂` gives one of `aᵢ c₁ c₂` (closed `aᵢ`). -/
theorem peelA {a₁ a₂ : GT Nat} (h₁ : Cl a₁) (h₂ : Cl a₂) (h : NfTwinAt 2 (S ⬝ a₁) (S ⬝ a₂)) :
    NfTwinAt 2 a₁ a₂ := by
  obtain ⟨w, hw, s₁, s₂⟩ := h
  have lift : ∀ {a : GT Nat}, Cl a → GT.Steps (S ⬝ a ⬝ c 1 ⬝ c 2) w →
      ∃ U, GT.Steps (a ⬝ c 2 ⬝ c 3) U ∧ R88PeelA.bsub U = w := fun {a} ha s => by
    have r := steps_to_normal hw s (.single (.S_red a (c 1) (c 2)))
    have e : R88PeelA.bsub (a ⬝ c 2 ⬝ c 3) = a ⬝ c 2 ⬝ (c 1 ⬝ c 2) := by
      simp [R88PeelA.bsub, R88PeelA.sub_id (noThree_Cl ha)]
    rw [← e] at r
    exact R88PeelA.Steps.lift_sub r
  obtain ⟨U₁, a₁', e₁⟩ := lift h₁ s₁
  obtain ⟨U₂, a₂', e₂⟩ := lift h₂ s₂
  have n1 : ∀ {a : GT Nat}, Cl a → R88PeelA.noOne (a ⬝ c 2 ⬝ c 3) = true := fun ha => by
    simp [R88PeelA.noOne, noOne_Cl ha]
  have hU : U₁ = U₂ := R88PeelA.sub_inj (R88PeelA.Steps.no1 a₁' (n1 h₁)) (R88PeelA.Steps.no1 a₂' (n1 h₂))
    (e₁.trans e₂.symm)
  subst hU
  have nU : Normal U₁ := fun v s => hw _ (e₁ ▸ R88PeelA.Step.bsub_step s)
  let φ : Nat → Nat := fun n => n - 1
  refine ⟨U₁.map φ, normal_map nU, ?_, ?_⟩
  · have := GT.Steps.map φ a₁'
    simp only [GT.map, map_Cl h₁] at this
    exact this
  · have := GT.Steps.map φ a₂'
    simp only [GT.map, map_Cl h₂] at this
    exact this

/-- **Lemma B on normal forms**: a common normal form of `S S Xᵢ c₁ c₂` gives one of `Xᵢ c₁ c₂`. -/
theorem peelB {X₁ X₂ : GT Nat} (h : NfTwinAt 2 (S ⬝ S ⬝ X₁) (S ⬝ S ⬝ X₂)) : NfTwinAt 2 X₁ X₂ := by
  obtain ⟨w, hw, s₁, s₂⟩ := h
  obtain ⟨M₁, m₁, e₁⟩ := R88Eta.steps_rigid (steps_to_normal hw s₁ (R88Eta.ss_steps X₁ 1 2))
  obtain ⟨M₂, m₂, e₂⟩ := R88Eta.steps_rigid (steps_to_normal hw s₂ (R88Eta.ss_steps X₂ 1 2))
  have hM : M₁ = M₂ := by rw [e₁] at e₂; injection e₂
  subst hM
  exact ⟨M₁, fun v s => hw (c 1 ⬝ c 2 ⬝ v) (by rw [e₁]; exact GT.Step.appR s), m₁, m₂⟩

/-- **(c) peel shapes are R56-reducible** [kernel]: a closed normal distinct pair of peel shape with a common normal
form at arity 2 is R56-reducible (`C = S □` or `C = S S □`; the hole pair is an R56 twin at arity 2). -/
theorem reducible_of_peel {x y : GT Nat} (hx : Cl x) (hy : Cl y) (nx : Normal x) (ny : Normal y) (hne : x ≠ y)
    (h : NfTwinAt 2 x y) (hp : PeelShape x y) : R56Reducible x y := by
  rcases hp with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · have tw : R56Twin a b := ⟨normal_appR nx, normal_appR ny, fun e => hne (e ▸ rfl), 2, peelA hx.2 hy.2 h⟩
    exact ⟨false, true, S, a, S, b, rfl, rfl, .leafS, .hole tw, rfl⟩
  · have tw : R56Twin a b := ⟨normal_appR nx, normal_appR ny, fun e => hne (e ▸ rfl), 2, peelB h⟩
    exact ⟨false, true, S ⬝ S, a, S ⬝ S, b, rfl, rfl, .app .leafS .leafS, .hole tw, rfl⟩

/-! ## Conservation: normal forms at the lower arities; deciding the twin law -/

theorem sn_appN {x : GT Nat} : ∀ {N : Nat}, SN (appN x N) → ∀ k, k ≤ N → SN (appN x k)
  | 0, h, k, hk => by rw [Nat.le_zero.mp hk]; exact h
  | N + 1, h, k, hk => by
    rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
    · exact sn_appN (sn_appL h) k (by omega)
    · rw [show k = N + 1 by omega]; exact h

/-- with normal forms on both sides, the twin law is a common normal form. -/
theorem nfTwin_of_twin {n : Nat} {x y : GT Nat} (sx : SN (appN x n)) (sy : SN (appN y n)) (h : TwinAt n x y) :
    NfTwinAt n x y := by
  obtain ⟨n₁, hn₁, r₁⟩ := wn_of_sn sx
  obtain ⟨n₂, hn₂, r₂⟩ := wn_of_sn sy
  obtain ⟨w, a₁, a₂⟩ := h
  have e : n₁ = n₂ :=
    hn₁.steps_eq (steps_to_normal hn₂ (steps_to_normal hn₂ r₂ a₂) (steps_to_normal hn₁ r₁ a₁))
  exact ⟨n₁, hn₁, r₁, e ▸ r₂⟩

/-- with normal forms on both sides, the twin law is decidable. -/
theorem twin_dec {n : Nat} {x y : GT Nat} (sx : SN (appN x n)) (sy : SN (appN y n)) :
    TwinAt n x y ∨ ¬ TwinAt n x y := by
  obtain ⟨n₁, hn₁, r₁⟩ := wn_of_sn sx
  obtain ⟨n₂, hn₂, r₂⟩ := wn_of_sn sy
  rcases Decidable.em (n₁ = n₂) with e | e
  · exact .inl ⟨n₁, r₁, e ▸ r₂⟩
  · exact .inr fun ⟨_, a₁, a₂⟩ => e
      (hn₁.steps_eq (steps_to_normal hn₂ (steps_to_normal hn₂ r₂ a₂) (steps_to_normal hn₁ r₁ a₁)))

/-! ## AR₀, C100, AR -/

/-- **AR₀ modulo conservation** [kernel]: every closed irreducible free-atom twin pair is an arity-1 twin pair. -/
theorem ar0_of_conservation (hC : Conservation) : R91P1.AR0 := by
  intro x y hx hy ⟨nx, ny, hne, N, w, hw, s₁, s₂⟩ hirr
  have snx : SN (appN x N) := hC _ ⟨w, hw, s₁⟩
  have sny : SN (appN y N) := hC _ ⟨w, hw, s₂⟩
  match N, snx, sny, s₁, s₂ with
  | 0, _, _, s₁, s₂ => exact absurd ((nx.steps_eq s₁).trans (ny.steps_eq s₂).symm) hne
  | 1, _, _, s₁, s₂ => exact ⟨nx, ny, hne, w, hw, s₁, s₂⟩
  | m + 2, snx, sny, s₁, s₂ =>
    have t1 : ∀ h1 : TwinAt 1 x y, R91P1.Twin1 x y := fun h1 =>
      ⟨nx, ny, hne, nfTwin_of_twin (sn_appN snx 1 (by omega)) (sn_appN sny 1 (by omega)) h1⟩
    rcases collapseGT hx hy nx ny hne (m + 2) ⟨w, s₁, s₂⟩ with h1 | ⟨h2, e₁, e₂⟩
    · exact t1 h1
    · rcases dispatch hx hy nx ny hne h2 e₁ e₂ with hnn | hp
      · rcases twin_dec (sn_appN snx 1 (by omega)) (sn_appN sny 1 (by omega)) with h1 | h1
        · exact t1 h1
        · exact absurd h1 hnn
      · exact absurd (reducible_of_peel hx hy nx ny hne
          (nfTwin_of_twin (sn_appN snx 2 (by omega)) (sn_appN sny 2 (by omega)) h2) hp) hirr

/-- **C100** (R88): every closed free-atom twin pair strict at arity 2 has peel shape. -/
def C100 : Prop := ∀ x y : GT Nat, Cl x → Cl y → Normal x → Normal y → x ≠ y →
  NfTwinAt 2 x y → ¬ NfTwinAt 1 x y → PeelShape x y

/-- **C100 modulo conservation** [kernel]. -/
theorem c100_of_conservation (hC : Conservation) : C100 := by
  intro x y hx hy nx ny hne ⟨w, hw, s₁, s₂⟩ hn1
  have sx := sn_appN (hC _ ⟨w, hw, s₁⟩) 1 (by omega)
  have sy := sn_appN (hC _ ⟨w, hw, s₂⟩) 1 (by omega)
  have no1 : ¬ TwinAt 1 x y := fun h1 => hn1 (nfTwin_of_twin sx sy h1)
  rcases eta2GT hx hy ⟨w, s₁, s₂⟩ with h1 | ⟨e₁, e₂⟩
  · exact absurd h1 no1
  · rcases dispatch hx hy nx ny hne ⟨w, s₁, s₂⟩ e₁ e₂ with hnn | hp
    · exact absurd no1 hnn
    · exact hp

/-- AR with `¬¬` on each pair's conclusion (classically equivalent to `R91P1.AR`). -/
def ARnn : Prop := ∀ x y : GT Nat, Cl x → Cl y → R56Twin x y → ¬¬ R91P1.ARRel x y

/-- **AR modulo conservation** [kernel], choice-free form (R91 Prop 1 (⇐), `R91P1.ar_nn`). -/
theorem ar_of_conservation (hC : Conservation) : ARnn :=
  fun _ _ hx hy ht => R91P1.ar_nn (ar0_of_conservation hC) hx hy ht

theorem rel_pos {N : Nat} (ih : ∀ x y : GT Nat, sz x + sz y < N → Cl x → Cl y → R56Twin x y → R91P1.ARRel x y) :
    ∀ {b : Bool} {u v : GT Nat}, R56Rel b u v → sz u + sz v < N → Cl u → Cl v → R91P1.ARRel u v := by
  intro b u v h
  induction h with
  | leafS => exact fun _ _ _ => .leafS
  | hole ht => exact fun hs hu hv => ih _ _ hs hu hv ht
  | app _ _ ihf ihx =>
    intro hs hu hv
    simp only [sz] at hs
    exact .app (ihf (by omega) hu.1 hv.1) (ihx (by omega) hu.2 hv.2)

theorem ar_of_dec_aux (h0 : R91P1.AR0) (hd : ∀ x y : GT Nat, R56Reducible x y ∨ ¬ R56Reducible x y) :
    ∀ N (x y : GT Nat), sz x + sz y < N → Cl x → Cl y → R56Twin x y → R91P1.ARRel x y := by
  intro N
  induction N with
  | zero => intro x y hs; exact absurd hs (Nat.not_lt_zero _)
  | succ N ih =>
    intro x y hs hx hy ht
    rcases hd x y with ⟨b, b', f, x₀, f', y₀, e1, e2, rf, rx, _⟩ | hirr
    · subst e1 e2
      simp only [sz] at hs
      have p1 := sz_pos f; have p2 := sz_pos x₀; have p3 := sz_pos f'; have p4 := sz_pos y₀
      exact .app (rel_pos ih rf (by omega) hx.1 hy.1) (rel_pos ih rx (by omega) hx.2 hy.2)
    · exact .hole (h0 x y hx hy ht hirr) hirr

/-- **AR₀ ⇒ AR, given the reducibility split** [kernel]: the one non-constructive step of R88 Prop 1 (⇐). -/
theorem ar_of_dec (h0 : R91P1.AR0) (hd : ∀ x y : GT Nat, R56Reducible x y ∨ ¬ R56Reducible x y) : R91P1.AR :=
  fun x y hx hy ht => ar_of_dec_aux h0 hd _ x y (Nat.lt_succ_self _) hx hy ht

/-! ## Outright (conservation proved) -/

/-- **AR₀** [kernel]. -/
theorem ar0 : R91P1.AR0 := ar0_of_conservation conservation

/-- **C100** [kernel]. -/
theorem c100 : C100 := c100_of_conservation conservation

/-- **AR (arity collapse)** [kernel], choice-free form: every closed free-atom twin pair is `¬¬`-a multi-hole
substitution of irreducible arity-1 twin pairs. -/
theorem ar : ARnn := ar_of_conservation conservation

/-- **AR** [kernel] in R91's exact form, given the reducibility split (excluded middle on `R56Reducible`). -/
theorem ar_of_em (hd : ∀ x y : GT Nat, R56Reducible x y ∨ ¬ R56Reducible x y) : R91P1.AR := ar_of_dec ar0 hd

/-! ## Witnesses at the use sites -/

theorem cl_Sk₁ : Cl (S ⬝ TwinKappa.Free.κ₁ : GT Nat) := Cl_toGT (Term.app Term.S TwinKappa.κ₁)
theorem cl_Sk₂ : Cl (S ⬝ TwinKappa.Free.κ₂ : GT Nat) := Cl_toGT (Term.app Term.S TwinKappa.κ₂)
theorem nf_Sk₁ : Normal (S ⬝ TwinKappa.Free.κ₁ : GT Nat) :=
  TwinKappa.Free.nf_SA (TwinKappa.Free.K₁_nf TwinKappa.Free.nf_S)
theorem nf_Sk₂ : Normal (S ⬝ TwinKappa.Free.κ₂ : GT Nat) :=
  TwinKappa.Free.nf_SA (TwinKappa.Free.K₂_nf TwinKappa.Free.nf_S)
theorem ne_Sk : (S ⬝ TwinKappa.Free.κ₁ : GT Nat) ≠ S ⬝ TwinKappa.Free.κ₂ := fun e => by
  injection e with _ e; exact TwinKappa.Free.K_ne_term S e

/-- `dispatch` at `S κᵢ` (every hypothesis inhabited; the pair is of peel shape). -/
theorem dispatch_inst :
    ¬¬ TwinAt 1 (S ⬝ TwinKappa.Free.κ₁) (S ⬝ TwinKappa.Free.κ₂) ∨
      PeelShape (S ⬝ TwinKappa.Free.κ₁) (S ⬝ TwinKappa.Free.κ₂) :=
  dispatch cl_Sk₁ cl_Sk₂ nf_Sk₁ nf_Sk₂ ne_Sk R91AE.inst_strict2.1 ⟨_, _, .refl _⟩ ⟨_, _, .refl _⟩

theorem nfTwin2_Sk : NfTwinAt 2 (S ⬝ TwinKappa.Free.κ₁) (S ⬝ TwinKappa.Free.κ₂) := by
  have hN : Normal (TwinKappa.Free.κN (c 2) : GT Nat) := by
    have := normal_map (φ := fun _ => 2) TwinKappa.Free.κN_nf
    exact this
  refine ⟨TwinKappa.Free.κN (c 2) ⬝ (c 1 ⬝ c 2),
    TwinKappa.Free.nf_app_of_hd hN (TwinKappa.Free.nf_cA (TwinKappa.Free.nf_c 2)) rfl, ?_, ?_⟩
  · exact .tail (.S_red _ _ _) (GT.Steps.congL (TwinKappa.Free.κ₁_app _))
  · exact .tail (.S_red _ _ _) (GT.Steps.congL (TwinKappa.Free.κ₂_app _))

/-- `reducible_of_peel` at `S κᵢ` (every hypothesis inhabited). -/
theorem peel_inst : R56Reducible (S ⬝ TwinKappa.Free.κ₁) (S ⬝ TwinKappa.Free.κ₂) :=
  reducible_of_peel cl_Sk₁ cl_Sk₂ nf_Sk₁ nf_Sk₂ ne_Sk nfTwin2_Sk (.inl ⟨_, _, rfl, rfl⟩)

/-- `c100` at `S κᵢ`: every hypothesis inhabited (strict at arity 2: the arity-1 instances are distinct normal
forms). -/
theorem c100_inst : PeelShape (S ⬝ TwinKappa.Free.κ₁) (S ⬝ TwinKappa.Free.κ₂) := by
  refine c100 _ _ cl_Sk₁ cl_Sk₂ nf_Sk₁ nf_Sk₂ ne_Sk nfTwin2_Sk ?_
  rintro ⟨w, hw, s₁, s₂⟩
  have n₁ : Normal (S ⬝ TwinKappa.Free.κ₁ ⬝ c 1 : GT Nat) :=
    TwinKappa.Free.nf_SAB (TwinKappa.Free.K₁_nf TwinKappa.Free.nf_S) (TwinKappa.Free.nf_c 1)
  have n₂ : Normal (S ⬝ TwinKappa.Free.κ₂ ⬝ c 1 : GT Nat) :=
    TwinKappa.Free.nf_SAB (TwinKappa.Free.K₂_nf TwinKappa.Free.nf_S) (TwinKappa.Free.nf_c 1)
  have e := (n₁.steps_eq s₁).trans (n₂.steps_eq s₂).symm
  injection e with e _
  exact ne_Sk e

theorem cl_k₁ : Cl (TwinKappa.Free.κ₁ : GT Nat) := Cl_toGT TwinKappa.κ₁
theorem cl_k₂ : Cl (TwinKappa.Free.κ₂ : GT Nat) := Cl_toGT TwinKappa.κ₂

theorem r56Twin_kappa : R56Twin (TwinKappa.Free.κ₁ : GT Nat) TwinKappa.Free.κ₂ :=
  ⟨TwinKappa.Free.K₁_nf TwinKappa.Free.nf_S, TwinKappa.Free.K₂_nf TwinKappa.Free.nf_S, TwinKappa.Free.K_ne_term S,
    1, TwinKappa.Free.kappa_nfTwin1⟩

/-- `ar0` at the kernel twin pair κ (closed, R56 twin, irreducible: every hypothesis inhabited). -/
theorem ar0_inst : R91P1.Twin1 (TwinKappa.Free.κ₁ : GT Nat) TwinKappa.Free.κ₂ :=
  ar0 _ _ cl_k₁ cl_k₂ r56Twin_kappa TwinKappa.Free.kappa_irreducible.not_R56Reducible

/-- `ar` at κ and at the reducible pair `S κᵢ`. -/
theorem ar_inst : ¬¬ R91P1.ARRel (TwinKappa.Free.κ₁ : GT Nat) TwinKappa.Free.κ₂ ∧
    ¬¬ R91P1.ARRel (S ⬝ TwinKappa.Free.κ₁ : GT Nat) (S ⬝ TwinKappa.Free.κ₂) :=
  ⟨ar _ _ cl_k₁ cl_k₂ r56Twin_kappa,
    ar _ _ cl_Sk₁ cl_Sk₂ ⟨nf_Sk₁, nf_Sk₂, ne_Sk, 2, nfTwin2_Sk⟩⟩

/-! ## Branch coverage (Stage 564 review n2)

`ar0_inst` takes `ar0`'s arity-1 branch (κ's R56 twin law is given at n = 1); `ar0_inst2` gives κ's twin law at
n = 2, so `ar0`'s `m + 2` branch (collapse) has a jointly inhabited instance. The pair `S (S S) κᵢ` (closed, normal,
distinct, twins at arities 1 and 2, both sides in the η-case at arity 2, of class (Sxy, Sxy), not of peel shape) runs
the non-peel branch: collapse → dispatch → `cellSxy` → `twin_dec` (`sxy_path_inst`), and meets all of `cellSxy`'s
hypotheses at once (`ARCell`-joint instance `cellSxy_joint`). It is R56-reducible (context `S (S S) □`,
`sxy_reducible`), so it is not an `ar0` instance. Not reached, and why:
* `ar0`'s collapse → dispatch → `twin_dec` path on an **irreducible** pair needs an irreducible closed twin pair with
  both sides in the η-case (`x c₁ ⟶* S p q`), so with an `S`-headed arity-1 normal form. The only kernel-irreducible
  pairs are K(V) (`TwinKappa.Free.K_irreducible`), and `K₁ V c₁`, `K₂ V c₁` have `c₁`-headed normal forms (checked in
  Python for every normal V ≤ 5 leaves; for κ, `κN (c 1)`), so no K(V) enters the η-case; a new irreducibility proof
  (non-twin proofs for every sub-pair position, as for K(V)) is beyond a review fix.
* A strict arity-2 pair (twins at 2, not at 1) takes the peel branch (`dispatch_inst`, `c100_inst`), and by
  `reducible_of_peel` it is R56-reducible, so it is never an `ar0` instance.
* `c100`'s non-peel branches (twin at arity 1 from the η-split; `¬¬` twin at arity 1 from `dispatch`) contradict the
  hypothesis `¬ NfTwinAt 1`, and `dispatch`'s other non-peel cells (`S` side; (Sx, SSX), (SSX, Sxy), (Sx, Sxy)) are
  refuted by `not_E1_S`, the state cells and Theorem 1: these branches have no instance by the theorems themselves. -/

/-- `ar0` with κ's R56 twin law at arity 2 (common normal form `κN c₁ ⬝ c₂`): the `m + 2` branch, jointly inhabited. -/
theorem ar0_inst2 : R91P1.Twin1 (TwinKappa.Free.κ₁ : GT Nat) TwinKappa.Free.κ₂ :=
  ar0 _ _ cl_k₁ cl_k₂
    ⟨TwinKappa.Free.K₁_nf TwinKappa.Free.nf_S, TwinKappa.Free.K₂_nf TwinKappa.Free.nf_S, TwinKappa.Free.K_ne_term S,
      2, TwinKappa.Free.κN (c 1) ⬝ c 2,
      TwinKappa.Free.nf_app_of_hd TwinKappa.Free.κN_nf (TwinKappa.Free.nf_c 2) rfl,
      GT.Steps.congL (TwinKappa.Free.κ₁_app _), GT.Steps.congL (TwinKappa.Free.κ₂_app _)⟩
    TwinKappa.Free.kappa_irreducible.not_R56Reducible

theorem cl_SSSk₁ : Cl (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁ : GT Nat) := ⟨⟨trivial, trivial, trivial⟩, cl_k₁⟩
theorem cl_SSSk₂ : Cl (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂ : GT Nat) := ⟨⟨trivial, trivial, trivial⟩, cl_k₂⟩
theorem nf_SSSk₁ : Normal (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁ : GT Nat) :=
  TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_SA TwinKappa.Free.nf_S) (TwinKappa.Free.K₁_nf TwinKappa.Free.nf_S)
theorem nf_SSSk₂ : Normal (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂ : GT Nat) :=
  TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_SA TwinKappa.Free.nf_S) (TwinKappa.Free.K₂_nf TwinKappa.Free.nf_S)
theorem ne_SSSk : (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁ : GT Nat) ≠ S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂ := fun e => by
  injection e with _ e; exact TwinKappa.Free.K_ne_term S e

/-- `S (S S) κᵢ c₁ ⟶* S (κN c₁) (c₁ (κN c₁))` (two root steps, then κ inside). -/
theorem SSSk₁_c1 : GT.Steps (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁ ⬝ c 1 : GT Nat)
    (S ⬝ TwinKappa.Free.κN (c 1) ⬝ (c 1 ⬝ TwinKappa.Free.κN (c 1))) :=
  .tail (.S_red _ _ _) (.tail (.S_red _ _ _) ((GT.Steps.congL (GT.Steps.congR (TwinKappa.Free.κ₁_app _))).trans
    (GT.Steps.congR (GT.Steps.congR (TwinKappa.Free.κ₁_app _)))))

theorem SSSk₂_c1 : GT.Steps (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂ ⬝ c 1 : GT Nat)
    (S ⬝ TwinKappa.Free.κN (c 1) ⬝ (c 1 ⬝ TwinKappa.Free.κN (c 1))) :=
  .tail (.S_red _ _ _) (.tail (.S_red _ _ _) ((GT.Steps.congL (GT.Steps.congR (TwinKappa.Free.κ₂_app _))).trans
    (GT.Steps.congR (GT.Steps.congR (TwinKappa.Free.κ₂_app _)))))

theorem nf_SSSk_w : Normal (S ⬝ TwinKappa.Free.κN (c 1) ⬝ (c 1 ⬝ TwinKappa.Free.κN (c 1)) : GT Nat) :=
  TwinKappa.Free.nf_SAB TwinKappa.Free.κN_nf (TwinKappa.Free.nf_cA TwinKappa.Free.κN_nf)

theorem twin1_SSSk : TwinAt 1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) :=
  ⟨_, SSSk₁_c1, SSSk₂_c1⟩

theorem twin2_SSSk : TwinAt 2 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) :=
  TwinKappa.Free.TwinAt.add twin1_SSSk 1

theorem e1_SSSk₁ : E1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) := ⟨_, _, SSSk₁_c1⟩
theorem e1_SSSk₂ : E1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) := ⟨_, _, SSSk₂_c1⟩

theorem not_peel_SSSk : ¬ PeelShape (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) := by
  rintro (⟨a, b, e, -⟩ | ⟨a, b, e, -⟩)
  · injection e with e _; cases e
  · injection e with e _; injection e with _ e; cases e

/-- **one pair meeting all of `ARCell.cellSxy`'s hypotheses at once** (x₁ = x₂ = S S, yᵢ = κᵢ). -/
theorem cellSxy_joint : ¬¬ TwinAt 1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) :=
  ARCell.cellSxy ⟨trivial, trivial⟩ cl_k₁ ⟨trivial, trivial⟩ cl_k₂ (by decide) (by decide) ne_SSSk twin2_SSSk
    ⟨_, _, SSSk₁_c1⟩ ⟨_, _, SSSk₂_c1⟩

/-- `dispatch` at `S (S S) κᵢ`: every hypothesis inhabited, and the pair is not of peel shape, so the `(Sxy, Sxy)`
branch (`cellSxy`) is the one taken. -/
theorem dispatch_inst_sxy : ¬¬ TwinAt 1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) := by
  rcases dispatch cl_SSSk₁ cl_SSSk₂ nf_SSSk₁ nf_SSSk₂ ne_SSSk twin2_SSSk e1_SSSk₁ e1_SSSk₂ with h | h
  · exact h
  · exact absurd h not_peel_SSSk

/-- **collapse → dispatch → `twin_dec`** at `S (S S) κᵢ` (twin law given at arity 2), as inside `ar0`'s `m + 2`
branch, with SN at arity 1 from conservation: every hypothesis of each step inhabited. -/
theorem sxy_path_inst : NfTwinAt 1 (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) := by
  have sx : SN (appN (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁ : GT Nat) 1) := conservation _ ⟨_, nf_SSSk_w, SSSk₁_c1⟩
  have sy : SN (appN (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂ : GT Nat) 1) := conservation _ ⟨_, nf_SSSk_w, SSSk₂_c1⟩
  rcases collapseGT cl_SSSk₁ cl_SSSk₂ nf_SSSk₁ nf_SSSk₂ ne_SSSk 2 twin2_SSSk with h1 | ⟨h2, e₁, e₂⟩
  · exact nfTwin_of_twin sx sy h1
  · rcases dispatch cl_SSSk₁ cl_SSSk₂ nf_SSSk₁ nf_SSSk₂ ne_SSSk h2 e₁ e₂ with hnn | hp
    · rcases twin_dec sx sy with h1 | h1
      · exact nfTwin_of_twin sx sy h1
      · exact absurd h1 hnn
    · exact absurd hp not_peel_SSSk

/-- `S (S S) κᵢ` is R56-reducible (context `S (S S) □`, hole pair κ), so it is not an `ar0` instance. -/
theorem sxy_reducible : R56Reducible (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₁) (S ⬝ (S ⬝ S) ⬝ TwinKappa.Free.κ₂) :=
  ⟨false, true, S ⬝ (S ⬝ S), TwinKappa.Free.κ₁, S ⬝ (S ⬝ S), TwinKappa.Free.κ₂, rfl, rfl,
    .app .leafS (.app .leafS .leafS), .hole r56Twin_kappa, rfl⟩

end ARCollapse
