--! # Stage 446: TwinInf — the W13 grammar of marked twin contexts, its block chains, and NoHnf of split heads
-- Infrastructure for `∀ n, InfAgree n t₁ t₂` (`t_i = C₀[twin_i]`, `TreeAut.lean`), after the W13 design
-- (`docs/rta97-w13-design-2026-12-04.md`). A marked term is a `Ctx` (`Twins.lean`) whose hole `Y` stands for the
-- twin; S steps on marked terms are `CStep` (`Latent.lean`) and survive both fillings (`CSteps.fill`), and the
-- applied hole `Y u` reduces in both fillings to `twinN u` (`twin₁_app`, `twin₂_app`; here `delta_fill`).
--
-- **Blocks.** `T = S (S S)`, `B = S (S (S Y))`, `Q₀ = S B T`, `Q_{j+1} = T Q_j` (`Tc`, `Bc`, `Qc`; `C₀ = S S S B T`).
--
-- **The grammar** (`Gr`, one inductive indexed by a `Kind`; the five W13 predicates are its slices `QH`, `GQ`,
-- `TF`, `YA`, `YF`, and `Good`). Trailing arguments are added one at a time by the `…More` constructors, so the
-- arity/case analysis of the W13 peel is a `cases` on the derivation (never on term equality: `Tc (Qc m) c` and
-- `Qc (m+1) c` are the same term, and the proofs never parse terms):
--
--   * `QH x`: `x = Q_m`, or `GQ x`;
--   * `GQ t`: `t = Q_m x r₁ … r_k` with `QH x`, every `r_i` `Good`;
--   * `TF t`: `t = T x c r₁ … r_k` with `GQ x`, `GQ c` (the GQ-c restriction), every `r_i` `Good`;
--   * `YA u`: `GQ u`, or `u = T x c` with `GQ x`, `GQ c`;
--   * `YF t`: `t = Y u r₁ … r_k` with `YA u`, every `r_i` `Good`;
--   * `Good t`: `AppliedHoles t`, `S a`, `S a b` (`a`, `b` `Good`), `GQ t`, `TF t`, or `YF t`.
--
-- Bare blocks and a bare `Y` are never `Good`.
--
-- **The peel** (`good_peel`): every `Good D` is applied-hole (`AppliedHoles`, joinable fillings), or reduces by
-- marked S steps to an hnf `S a` / `S a b` with `Good` components, or `Splits`: both fillings reduce to `E c` with
-- `Good E`, `Good c` and `NoHnf` of both fillings of `E`. The cases are the W13 table (2S, 3T, 4T, 5Q, 6Q, 7Q, 8Q0,
-- 9Y, 10Y); `root_chain` takes `C₀` to a `Good` context in 5 marked steps.
--
-- **NoHnf** (W13 §b): in the filled world the split heads lie in the head-cycle invariant `Inv` (Q-spine states
-- `Q_j x r⃗` with `QH x` and `j = 0 ∨ r⃗ ≠ []`, and Y-states `twin u r⃗` with `YA u`), which every head step sequence
-- re-enters after at least one head step (`inv_next`); `NoHnf.of_headCycle` (`HeadNorm.lean`) concludes. The
-- twin-specific input is only `TwinHead`: `twin u` head-reduces to `u Z X` (5 steps for `twin₁`, 3 for `twin₂`).
import CombinatorCalculusPlayground.Universality.InfAgree
import CombinatorCalculusPlayground.Universality.Latent
import CombinatorCalculusPlayground.Universality.TreeAut
import CombinatorCalculusPlayground.Universality.Sawtooth

open Term

namespace TwinInf

/-! ## Blocks -/

/-- `T = S (S S)`. -/
def Tc : Ctx := .app .S (.app .S .S)

/-- `B = S (S (S Y))`. -/
def Bc : Ctx := .app .S (.app .S (.app .S .hole))

/-- The tower blocks `Q₀ = S B T`, `Q_{j+1} = T Q_j`. -/
def Qc : Nat → Ctx
  | 0 => .app (.app .S Bc) Tc
  | j + 1 => .app Tc (Qc j)

theorem Qc_succ (j : Nat) : Qc (j + 1) = .app Tc (Qc j) := rfl

/-- `C₀ = S S S B T`. -/
theorem C₀_eq : C₀ = .app (.app (.app (.app .S .S) .S) Bc) Tc := rfl

/-! ## The applied hole: `Y u ⟶* twinN u` in both fillings -/

/-- The two twins. -/
def IsTwin (tw : Term) : Prop := tw = twin₁ ∨ tw = twin₂

theorem isTwin₁ : IsTwin twin₁ := Or.inl rfl
theorem isTwin₂ : IsTwin twin₂ := Or.inr rfl

/-- `W = u (S u) (S u (S u))`, marked. -/
def twinWC (u : Ctx) : Ctx := .app (.app u (.app .S u)) (.app (.app .S u) (.app .S u))

/-- `twinN u = u W (u W (S u W))`, marked. -/
def twinNC (u : Ctx) : Ctx :=
  .app (.app u (twinWC u)) (.app (.app u (twinWC u)) (.app (.app .S u) (twinWC u)))

theorem fill_twinNC (u : Ctx) (t : Term) : fill (twinNC u) t = twinN (fill u t) := rfl

/-- **δ**: the applied hole `Y u` reduces to `twinN u` in both twin fillings. -/
theorem delta_fill {tw : Term} (htw : IsTwin tw) (u : Ctx) :
    fill (.app .hole u) tw ⟶* fill (twinNC u) tw := by
  rcases htw with rfl | rfl
  · exact twin₁_app (fill u twin₁)
  · exact twin₂_app (fill u twin₂)

/-! ## The grammar -/

/-- The slices of the W13 grammar. -/
inductive Kind
  | qh | gq | tf | ya | yf | good

/-- **The W13 grammar** of marked terms, one inductive indexed by the slice (`Kind`). -/
inductive Gr : Kind → Ctx → Prop
  /-- A bare block is a Q-chain. -/
  | qblk (m : Nat) : Gr .qh (Qc m)
  /-- A Q-headed term is a Q-chain. -/
  | qgq {x : Ctx} : Gr .gq x → Gr .qh x
  /-- `Q_m x` with `QH x`. -/
  | gq1 (m : Nat) {x : Ctx} : Gr .qh x → Gr .gq (.app (Qc m) x)
  /-- One more `Good` argument on a Q-headed term. -/
  | gqMore {t r : Ctx} : Gr .gq t → Gr .good r → Gr .gq (.app t r)
  /-- `T x c` with `GQ x`, `GQ c`. -/
  | tf0 {x c : Ctx} : Gr .gq x → Gr .gq c → Gr .tf (.app (.app Tc x) c)
  /-- One more `Good` argument on a T-headed term. -/
  | tfMore {t r : Ctx} : Gr .tf t → Gr .good r → Gr .tf (.app t r)
  /-- The argument of an applied hole: a Q-headed term, … -/
  | yaGQ {u : Ctx} : Gr .gq u → Gr .ya u
  /-- … or exactly `T x c` with `GQ x`, `GQ c`. -/
  | yaT {x c : Ctx} : Gr .gq x → Gr .gq c → Gr .ya (.app (.app Tc x) c)
  /-- `Y u` with `YA u`. -/
  | yf0 {u : Ctx} : Gr .ya u → Gr .yf (.app .hole u)
  /-- One more `Good` argument on a Y-headed term. -/
  | yfMore {t r : Ctx} : Gr .yf t → Gr .good r → Gr .yf (.app t r)
  /-- Every hole applied (in particular every hole-free term, e.g. `S`). -/
  | ah {D : Ctx} : AppliedHoles D → Gr .good D
  /-- `S a`. -/
  | s1 {a : Ctx} : Gr .good a → Gr .good (.app .S a)
  /-- `S a b`. -/
  | s2 {a b : Ctx} : Gr .good a → Gr .good b → Gr .good (.app (.app .S a) b)
  | gGQ {t : Ctx} : Gr .gq t → Gr .good t
  | gTF {t : Ctx} : Gr .tf t → Gr .good t
  | gYF {t : Ctx} : Gr .yf t → Gr .good t

/-- Q-chain: a bare block or a Q-headed term. -/
abbrev QH (C : Ctx) : Prop := Gr .qh C
/-- Q-headed with at least one argument. -/
abbrev GQ (C : Ctx) : Prop := Gr .gq C
/-- T-headed: `T x c r⃗`. -/
abbrev TF (C : Ctx) : Prop := Gr .tf C
/-- The argument of an applied hole. -/
abbrev YA (C : Ctx) : Prop := Gr .ya C
/-- Y-headed: `Y u r⃗`. -/
abbrev YF (C : Ctx) : Prop := Gr .yf C
/-- **Good** marked terms. -/
abbrev Good (C : Ctx) : Prop := Gr .good C

theorem good_S : Good .S := .ah trivial

theorem good_SS : Good (.app .S .S) := .s1 good_S

theorem good_of_ya {u : Ctx} (h : YA u) : Good u := by
  cases h with
  | yaGQ h => exact .gGQ h
  | yaT hx hc => exact .gTF (.tf0 hx hc)

/-- `x r` is Q-headed when `x` is a Q-chain and `r` is Q-headed (a block takes a `QH` argument, a Q-headed
term a `Good` one). -/
theorem gq_app {x r : Ctx} (hx : QH x) (hr : GQ r) : GQ (.app x r) := by
  cases hx with
  | qblk m => exact .gq1 m (.qgq hr)
  | qgq hx => exact .gqMore hx (.gGQ hr)

/-- `c₀ = x (T x)` (case 8Q0). -/
def c0 (x : Ctx) : Ctx := .app x (.app Tc x)

/-- `u₀ = T x c₀` (case 8Q0). -/
def u0 (x : Ctx) : Ctx := .app (.app Tc x) (c0 x)

theorem gq_c0 {x : Ctx} (hx : QH x) : GQ (c0 x) := by
  cases hx with
  | qblk m => exact .gq1 m (.qblk (m + 1))
  | qgq hx => exact .gqMore hx (.s2 good_SS (.gGQ hx))

/-- `u₀ = T x c₀` is a hole argument: `Q_{m+1} c₀` when `x = Q_m`, a `T x c` otherwise. -/
theorem ya_u0 {x : Ctx} (hx : QH x) : YA (u0 x) := by
  cases hx with
  | qblk m => exact .yaGQ (.gq1 (m + 1) (.qgq (gq_c0 (.qblk m))))
  | qgq hx => exact .yaT hx (gq_c0 (.qgq hx))

/-! ## The block chains (marked S steps, generic in the subterms) -/

/-- `n` marked head steps (`cHeadStep?`, `Exposure.lean`), for the concrete checks below. -/
def cHeads : Nat → Ctx → Option Ctx
  | 0, C => some C
  | n + 1, C => (cHeadStep? C).bind (cHeads n)

-- Concrete checks (TDD): the generic chains below are the actual marked head steps on instances.
-- 3T on `T (Q₀ S) (Q₁ S)`:
example : cHeads 2 (.app (.app Tc (.app (Qc 0) .S)) (.app (Qc 1) .S)) =
    some (.app (.app .S (.app (.app (Qc 0) .S) (.app (Qc 1) .S)))
      (.app (.app (Qc 1) .S) (.app (.app (Qc 0) .S) (.app (Qc 1) .S)))) := by decide
-- 4T on `T (Q₀ S) (Q₁ S) S`:
example : cHeads 3 (.app (.app (.app Tc (.app (Qc 0) .S)) (.app (Qc 1) .S)) .S) =
    some (.app (.app (.app (.app (Qc 0) .S) (.app (Qc 1) .S)) .S)
      (.app (.app (.app (Qc 1) .S) (.app (.app (Qc 0) .S) (.app (Qc 1) .S))) .S)) := by decide
-- 5Q on `Q₂ (Q₀ S)`:
example : cHeads 2 (.app (Qc 2) (.app (Qc 0) .S)) =
    some (.app (.app .S (.app (Qc 1) (.app (Qc 0) .S))) (.app (.app (Qc 0) .S) (.app (Qc 1) (.app (Qc 0) .S)))) := by
  decide
-- 6Q on `Q₁ (Q₀) S`:
example : cHeads 3 (.app (.app (Qc 1) (Qc 0)) .S) =
    some (.app (.app (.app (Qc 0) (Qc 0)) .S) (.app (.app (Qc 0) (.app (Qc 0) (Qc 0))) .S)) := by decide
-- 8Q0 on `Q₀ Q₃`:
example : cHeads 4 (.app (Qc 0) (Qc 3)) =
    some (.app (.app .hole (u0 (Qc 3))) (.app (c0 (Qc 3)) (u0 (Qc 3)))) := by decide
-- the root: `C₀` in 5 marked head steps:
example : cHeads 5 C₀ =
    some (.app (.app .hole (.app (Qc 0) (Qc 1))) (.app (Qc 1) (.app (Qc 0) (Qc 1)))) := by decide

/-- **3T**: `T x c ⟶² S (x c) (c (x c))`. -/
theorem chain_3T (x c : Ctx) :
    CSteps (.app (.app Tc x) c) (.app (.app .S (.app x c)) (.app c (.app x c))) :=
  .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _))

/-- **4T**: `T x c r ⟶³ x c r (c (x c) r)`. -/
theorem chain_4T (x c r : Ctx) :
    CSteps (.app (.app (.app Tc x) c) r) (.app (.app (.app x c) r) (.app (.app c (.app x c)) r)) :=
  .tail (.appL (.S_red _ _ _)) (.tail (.appL (.S_red _ _ _)) (.tail (.S_red _ _ _) (.refl _)))

/-- **5Q**: `Q_{j+1} x ⟶² S (Q_j x) (x (Q_j x))`. -/
theorem chain_5Q (j : Nat) (x : Ctx) :
    CSteps (.app (Qc (j + 1)) x) (.app (.app .S (.app (Qc j) x)) (.app x (.app (Qc j) x))) :=
  chain_3T (Qc j) x

/-- **6Q**: `Q_{j+1} x r ⟶³ Q_j x r (x (Q_j x) r)`. -/
theorem chain_6Q (j : Nat) (x r : Ctx) :
    CSteps (.app (.app (Qc (j + 1)) x) r)
      (.app (.app (.app (Qc j) x) r) (.app (.app x (.app (Qc j) x)) r)) :=
  chain_4T (Qc j) x r

/-- **8Q0**: `Q₀ x ⟶⁴ Y u₀ (c₀ u₀)` with `c₀ = x (T x)`, `u₀ = T x c₀`. -/
theorem chain_8Q0 (x : Ctx) :
    CSteps (.app (Qc 0) x) (.app (.app .hole (u0 x)) (.app (c0 x) (u0 x))) :=
  .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _))))

/-- The `Good` context reached from the root. -/
def Droot : Ctx := .app (.app .hole (.app (Qc 0) (Qc 1))) (.app (Qc 1) (.app (Qc 0) (Qc 1)))

/-- **The root chain**: `S S S B T ⟶ S B (S B) T ⟶ B T Q₀ ⟶ S (S Y) Q₀ Q₁ ⟶ S Y Q₁ (Q₀ Q₁) ⟶
Y (Q₀ Q₁) (Q₁ (Q₀ Q₁))`. -/
theorem root_chain : CSteps C₀ Droot :=
  .tail (.appL (.S_red _ _ _))
    (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _)))))

/-- **The root reaches a `Good` context** (case 9Y: `Y u v` with `u = Q₀ Q₁`, `v = Q₁ u`). -/
theorem root_good : Good Droot :=
  have hu : GQ (.app (Qc 0) (Qc 1)) := .gq1 0 (.qblk 1)
  .gYF (.yfMore (.yf0 (.yaGQ hu)) (.gGQ (.gq1 1 (.qgq hu))))

/-- `C₀` reaches a `Good` context; transport to `t₁`, `t₂` by `CSteps.fill` and `InfAgree.back`. -/
theorem root_reaches_good : ∃ D, CSteps C₀ D ∧ Good D := ⟨Droot, root_chain, root_good⟩

/-- Both root fillings reduce to the fillings of `Droot`. -/
theorem t_root_steps {tw : Term} : fill C₀ tw ⟶* fill Droot tw := root_chain.fill tw

/-- **4T, iterated** (with the child goodness): a T-headed term with one more argument `s` reduces to
`E r c` with `GQ E`, `Good r`, `Good c` (the split `E r | c`, case 4T then 7Q). -/
theorem tf_chain : ∀ {k : Kind} {t : Ctx}, Gr k t → k = .tf → ∀ {s : Ctx}, Good s →
    ∃ E r c, CSteps (.app t s) (.app (.app E r) c) ∧ GQ E ∧ Good r ∧ Good c := by
  intro k t h
  induction h with
  | @tf0 x c hx hc =>
    intro _ s hs
    have hxc : GQ (.app x c) := .gqMore hx (.gGQ hc)
    exact ⟨_, _, _, chain_4T x c s, hxc, hs, .gGQ (.gqMore (.gqMore hc (.gGQ hxc)) hs)⟩
  | @tfMore t r _ hr ih =>
    intro _ s hs
    obtain ⟨E, r', c, hst, hE, hr', hc⟩ := ih rfl hr
    exact ⟨.app E r', c, s, CSteps.congL hst, .gqMore hE hr', hc, hs⟩
  | _ => intro hk; cases hk

/-! ## The Q-spine head cycle (filled world) -/

/-- `T = S (S S)`, filled. -/
def Tf : Term := app S (app S S)

/-- The block `Q_j`, filled with `tw`. -/
def Qf (tw : Term) (j : Nat) : Term := fill (Qc j) tw

theorem Qf_succ (tw : Term) (j : Nat) : Qf tw (j + 1) = app Tf (Qf tw j) := rfl

/-- Filled Q-chains: a block, or a block applied to a Q-chain and arbitrary further arguments. -/
inductive QHf (tw : Term) : Term → Prop
  | blk (m : Nat) : QHf tw (Qf tw m)
  | gq (m : Nat) {x : Term} (xs : List Term) : QHf tw x → QHf tw (apps (Qf tw m) (x :: xs))

/-- Filled Q-headed terms (at least one argument, the first a Q-chain). -/
def GQf (tw x : Term) : Prop := ∃ m x' xs, x = apps (Qf tw m) (x' :: xs) ∧ QHf tw x'

/-- Filled hole arguments: Q-headed, or `T x c` with `x` Q-headed. -/
def YAf (tw u : Term) : Prop := GQf tw u ∨ ∃ x c, u = app (app Tf x) c ∧ GQf tw x

/-- **The P-states** (W13 §b): `Q_j x r⃗` with `QH x` and `j = 0 ∨ r⃗ ≠ []`. -/
def Pf (tw s : Term) : Prop := ∃ j x rs, s = apps (Qf tw j) (x :: rs) ∧ QHf tw x ∧ (j = 0 ∨ rs ≠ [])

/-- The Y-states: `twin u r⃗` with `YA u`. -/
def Yf (tw s : Term) : Prop := ∃ u rs, s = apps (app tw u) rs ∧ YAf tw u

/-- The head-cycle invariant. -/
def Inv (tw s : Term) : Prop := Pf tw s ∨ Yf tw s

/-- At least one head step. -/
def HeadPlus (t u : Term) : Prop := ∃ t₁, HeadStep t t₁ ∧ HeadSteps t₁ u

theorem HeadPlus.apps {t u : Term} (h : HeadPlus t u) (l : List Term) : HeadPlus (apps t l) (apps u l) :=
  let ⟨_, h1, h2⟩ := h
  ⟨_, h1.apps l, h2.congApps l⟩

theorem HeadPlus.trans {t u v : Term} (h : HeadPlus t u) (h' : HeadPlus u v) : HeadPlus t v :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, h1', h2'⟩ := h'
  ⟨_, h1, h2.trans (.tail h1' h2')⟩

/-- The twin-specific input: `tw u` head-reduces (at least one step) to `u Z X`. -/
def TwinHead (tw : Term) : Prop := ∀ u, ∃ Z X, HeadPlus (app tw u) (app (app u Z) X)

/-- `twin₁ u ⟶ₕ⁵ u Z (X Z)` with `X = S S S u`, `Z = u (S u) X` (the first steps of `twin₁_app`). -/
theorem twin₁_head : TwinHead twin₁ := fun u =>
  ⟨_, _, _, HeadStep.root _ _ u,
    .tail (.arg _ (.root _ _ _)) (.tail (.arg _ (.root _ _ _))
      (.tail (.root _ _ _) (.tail (.root _ _ _) (.refl _))))⟩

/-- `twin₂ u ⟶ₕ³ u Y' (S S S u Y')` with `Y' = S (S S S) S u` (the first steps of `twin₂_app`). -/
theorem twin₂_head : TwinHead twin₂ := fun u =>
  ⟨_, _, _, HeadStep.root _ _ u, .tail (.arg _ (.root _ _ _)) (.tail (.root _ _ _) (.refl _))⟩

theorem kFree_twin₁ : KFree twin₁ := kFree_iff.mp rfl
theorem kFree_twin₂ : KFree twin₂ := kFree_iff.mp rfl

theorem IsTwin.head {tw : Term} (h : IsTwin tw) : TwinHead tw := by
  rcases h with rfl | rfl
  · exact twin₁_head
  · exact twin₂_head

theorem IsTwin.kFree {tw : Term} (h : IsTwin tw) : KFree tw := by
  rcases h with rfl | rfl
  · exact kFree_twin₁
  · exact kFree_twin₂

/-- Fillings of a K-free term are K-free. -/
theorem kFree_fill {tw : Term} (h : KFree tw) : ∀ C : Ctx, KFree (fill C tw)
  | .hole => h
  | .S => KFree.S
  | .app f x => KFree.app (kFree_fill h f) (kFree_fill h x)

/-- A Q-headed term under further (at least one) arguments is a P-state. -/
theorem gqf_apps {tw x : Term} (hx : GQf tw x) {l : List Term} (hl : l ≠ []) : Pf tw (apps x l) := by
  obtain ⟨m, x', xs, rfl, h⟩ := hx
  exact ⟨m, x', xs ++ l, (apps_append _ (x' :: xs) l).symm, h,
    Or.inr (fun he => hl (List.append_eq_nil_iff.mp he).2)⟩

theorem gqf_app {tw x : Term} (hx : GQf tw x) (r : Term) : GQf tw (app x r) := by
  obtain ⟨m, x', xs, rfl, h⟩ := hx
  exact ⟨m, x', xs ++ [r], (apps_append _ (x' :: xs) [r]).symm, h⟩

/-- `T x c Z L ⟶ₕ³ x c Z (c (x c) Z) L`. -/
theorem tStep3 (x c Z : Term) (L : List Term) :
    HeadPlus (apps (app (app (app Tf x) c) Z) L) (apps x (c :: Z :: app (app c (app x c)) Z :: L)) :=
  HeadPlus.apps ⟨_, .arg _ (.root _ _ _), .tail (.arg _ (.root _ _ _)) (.tail (.root _ _ _) (.refl _))⟩ L

/-- A Y-state reaches a P-state in at least one head step. -/
theorem yf_next {tw : Term} (ht : TwinHead tw) {u : Term} (hu : YAf tw u) (L : List Term) :
    ∃ s, HeadPlus (apps (app tw u) L) s ∧ Pf tw s := by
  obtain ⟨Z, X, h⟩ := ht u
  have h1 := h.apps L
  rcases hu with hg | ⟨x, c, rfl, hx⟩
  · exact ⟨_, h1, gqf_apps hg (l := Z :: X :: L) (List.cons_ne_nil _ _)⟩
  · exact ⟨_, h1.trans (tStep3 x c Z (X :: L)), gqf_apps hx (List.cons_ne_nil _ _)⟩

/-- `Q₀ x L ⟶ₕ⁴ tw u₀ (c₀ u₀) L`, filled. -/
theorem q0_step (tw x : Term) (L : List Term) :
    HeadPlus (apps (Qf tw 0) (x :: L))
      (apps (app tw (app (app Tf x) (app x (app Tf x)))) (app (app x (app Tf x)) (app (app Tf x) (app x (app Tf x))) :: L)) :=
  HeadPlus.apps ⟨_, .root _ _ _, .tail (.root _ _ _) (.tail (.root _ _ _) (.tail (.root _ _ _) (.refl _)))⟩ L

/-- `Q_{j+1} x r L ⟶ₕ³ Q_j x r (x (Q_j x) r) L`, filled. -/
theorem qsucc_step (tw : Term) (j : Nat) (x r : Term) (L : List Term) :
    HeadPlus (apps (Qf tw (j + 1)) (x :: r :: L))
      (apps (Qf tw j) (x :: r :: app (app x (app (Qf tw j) x)) r :: L)) :=
  HeadPlus.apps (t := app (app (Qf tw (j + 1)) x) r)
    ⟨_, .arg _ (.root _ _ _), .tail (.arg _ (.root _ _ _)) (.tail (.root _ _ _) (.refl _))⟩ L

/-- `u₀ = T x c₀` is a filled hole argument for every filled Q-chain `x`. -/
theorem yaf_u0 {tw x : Term} (hx : QHf tw x) : YAf tw (app (app Tf x) (app x (app Tf x))) := by
  cases hx with
  | blk m =>
    exact Or.inl ⟨m + 1, app (Qf tw m) (Qf tw (m + 1)), [], rfl, QHf.gq m [] (QHf.blk (m + 1))⟩
  | gq m xs h => exact Or.inr ⟨_, _, rfl, ⟨m, _, xs, rfl, h⟩⟩

/-- **The head cycle**: every invariant state re-enters the invariant after at least one head step. -/
theorem inv_next {tw : Term} (ht : TwinHead tw) {s : Term} (hs : Inv tw s) :
    ∃ s', HeadPlus s s' ∧ Inv tw s' := by
  rcases hs with ⟨j, x, rs, rfl, hx, hj⟩ | ⟨u, rs, rfl, hu⟩
  · cases j with
    | zero => exact ⟨_, q0_step tw x rs, Or.inr ⟨_, _, rfl, yaf_u0 hx⟩⟩
    | succ j =>
      cases rs with
      | nil => simp at hj
      | cons r L =>
        exact ⟨_, qsucc_step tw j x r L, Or.inl ⟨j, x, _, rfl, hx, Or.inr (List.cons_ne_nil _ _)⟩⟩
  · obtain ⟨s', h, hP⟩ := yf_next ht hu rs
    exact ⟨s', h, Or.inl hP⟩

/-- **NoHnf of every invariant state** (`NoHnf.of_headCycle`). -/
theorem noHnf_of_inv {tw : Term} (ht : TwinHead tw) {s : Term} (hK : KFree s) (hs : Inv tw s) : NoHnf s :=
  NoHnf.of_headCycle hK (Inv tw)
    (fun _ h => let ⟨s', ⟨s₁, h1, h2⟩, h'⟩ := inv_next ht h; ⟨s₁, s', h1, h2, h'⟩) hs

/-! ## From the marked grammar to the filled invariant -/

theorem fill_gr {tw : Term} : ∀ {k : Kind} {C : Ctx}, Gr k C →
    (k = .qh → QHf tw (fill C tw)) ∧ (k = .gq → GQf tw (fill C tw)) := by
  intro k C h
  induction h with
  | qblk m => exact ⟨fun _ => QHf.blk m, (fun h => by cases h)⟩
  | qgq _ ih =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    obtain ⟨m, x', xs, he, h⟩ := ih.2 rfl
    exact he ▸ QHf.gq m xs h
  | gq1 m _ ih => exact ⟨(fun h => by cases h), fun _ => ⟨m, _, [], rfl, ih.1 rfl⟩⟩
  | gqMore _ _ ih _ => exact ⟨(fun h => by cases h), fun _ => gqf_app (ih.2 rfl) _⟩
  | _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

theorem qh_fill {tw : Term} {x : Ctx} (h : QH x) : QHf tw (fill x tw) := (fill_gr h).1 rfl

theorem gq_fill {tw : Term} {x : Ctx} (h : GQ x) : GQf tw (fill x tw) := (fill_gr h).2 rfl

theorem ya_fill {tw : Term} {u : Ctx} (h : YA u) : YAf tw (fill u tw) := by
  cases h with
  | yaGQ h => exact Or.inl (gq_fill h)
  | yaT hx _ => exact Or.inr ⟨_, _, rfl, gq_fill hx⟩

theorem yf_fill {tw : Term} : ∀ {k : Kind} {t : Ctx}, Gr k t → k = .yf → Yf tw (fill t tw) := by
  intro k t h
  induction h with
  | yf0 hu => exact fun _ => ⟨_, [], rfl, ya_fill hu⟩
  | @yfMore t r _ _ ih =>
    intro _
    obtain ⟨u, rs, he, hu⟩ := ih rfl
    refine ⟨u, rs ++ [fill r tw], ?_, hu⟩
    show app (fill t tw) (fill r tw) = _
    rw [apps_append, he]; rfl
  | _ => intro hk; cases hk

/-! ## NoHnf of the split heads (cases 6Q, 7Q, 8Q0, 9Y, 10Y) -/

/-- **A Q-headed term under one more argument has no hnf** (split heads of 6Q, 7Q with ≥ 2 arguments, 10Y). -/
theorem noHnf_gq_app {tw : Term} (htw : IsTwin tw) {t : Ctx} (ht : GQ t) (r : Ctx) :
    NoHnf (fill (.app t r) tw) :=
  noHnf_of_inv htw.head (kFree_fill htw.kFree _)
    (Or.inl (gqf_apps (gq_fill ht) (l := [fill r tw]) (List.cons_ne_nil _ _)))

/-- **`Q₀ x` has no hnf** (split head of 7Q with `j = 0` and one argument). -/
theorem noHnf_q0 {tw : Term} (htw : IsTwin tw) {x : Ctx} (hx : QH x) : NoHnf (fill (.app (Qc 0) x) tw) :=
  noHnf_of_inv htw.head (kFree_fill htw.kFree _) (Or.inl ⟨0, _, [], rfl, qh_fill hx, Or.inl rfl⟩)

/-- **A Y-headed term has no hnf** (split heads of 8Q0, 9Y). -/
theorem noHnf_yf {tw : Term} (htw : IsTwin tw) {t : Ctx} (ht : YF t) : NoHnf (fill t tw) :=
  noHnf_of_inv htw.head (kFree_fill htw.kFree _) (Or.inr (yf_fill ht rfl))

/-! ## The peel: every `Good` context is applied-hole, an hnf, or splits -/

/-- `D` reduces by marked S steps to an hnf `S a b` with `Good` components. -/
def Hnf2 (D : Ctx) : Prop := ∃ a b, CSteps D (.app (.app .S a) b) ∧ Good a ∧ Good b

/-- **The no-hnf split**: both fillings of `D` reduce to `E c` with `Good E`, `Good c`, and both fillings of
`E` head-divergent. -/
def Splits (D : Ctx) : Prop :=
  ∃ E c : Ctx, (∀ tw, IsTwin tw → fill D tw ⟶* fill (.app E c) tw) ∧ Good E ∧ Good c ∧
    ∀ tw, IsTwin tw → NoHnf (fill E tw)

theorem Splits.of_csteps {D E c : Ctx} (h : CSteps D (.app E c)) (hE : Good E) (hc : Good c)
    (hN : ∀ tw, IsTwin tw → NoHnf (fill E tw)) : Splits D :=
  ⟨E, c, fun tw _ => h.fill tw, hE, hc, hN⟩

theorem Splits.of_fill_steps {D D' : Ctx} (h : ∀ tw, IsTwin tw → fill D tw ⟶* fill D' tw) (h' : Splits D') :
    Splits D :=
  let ⟨E, c, hs, hE, hc, hN⟩ := h'
  ⟨E, c, fun tw htw => (h tw htw).trans (hs tw htw), hE, hc, hN⟩

/-- **3T** `T x c ⟶² S (x c) (c (x c))`. -/
theorem hnf2_3T {x c : Ctx} (hx : GQ x) (hc : GQ c) : Hnf2 (.app (.app Tc x) c) :=
  have hxc : GQ (.app x c) := .gqMore hx (.gGQ hc)
  ⟨_, _, chain_3T x c, .gGQ hxc, .gGQ (.gqMore hc (.gGQ hxc))⟩

/-- **5Q** `Q_{j+1} x ⟶² S (Q_j x) (x (Q_j x))`. -/
theorem hnf2_5Q (j : Nat) {x : Ctx} (hx : QH x) : Hnf2 (.app (Qc (j + 1)) x) :=
  have hq : GQ (.app (Qc j) x) := .gq1 j hx
  ⟨_, _, chain_5Q j x, .gGQ hq, .gGQ (gq_app hx hq)⟩

/-- **4T** (then 7Q): `T x c r⃗ s` splits. -/
theorem splits_4T {t s : Ctx} (ht : TF t) (hs : Good s) : Splits (.app t s) :=
  let ⟨_, _, _, hst, hE, hr, hc⟩ := tf_chain ht rfl hs
  Splits.of_csteps hst (.gGQ (.gqMore hE hr)) hc (fun _ htw => noHnf_gq_app htw hE _)

/-- **6Q**: `Q_{j+1} x r ⟶³ Q_j x r | x (Q_j x) r`. -/
theorem splits_6Q (j : Nat) {x r : Ctx} (hx : QH x) (hr : Good r) : Splits (.app (.app (Qc (j + 1)) x) r) :=
  have hq : GQ (.app (Qc j) x) := .gq1 j hx
  Splits.of_csteps (chain_6Q j x r) (.gGQ (.gqMore hq hr)) (.gGQ (.gqMore (gq_app hx hq) hr))
    (fun _ htw => noHnf_gq_app htw hq _)

/-- **7Q** (`≥ 2` arguments before the last): `t r | s` with `GQ t`. -/
theorem splits_7Q {t r s : Ctx} (ht : GQ t) (hr : Good r) (hs : Good s) : Splits (.app (.app t r) s) :=
  Splits.of_csteps (.refl _) (.gGQ (.gqMore ht hr)) hs (fun _ htw => noHnf_gq_app htw ht _)

/-- **7Q** (`j = 0`, one argument before the last): `Q₀ x | s`. -/
theorem splits_7Q0 {x s : Ctx} (hx : QH x) (hs : Good s) : Splits (.app (.app (Qc 0) x) s) :=
  Splits.of_csteps (.refl _) (.gGQ (.gq1 0 hx)) hs (fun _ htw => noHnf_q0 htw hx)

/-- **8Q0**: `Q₀ x ⟶⁴ Y u₀ | c₀ u₀`. -/
theorem splits_8Q0 {x : Ctx} (hx : QH x) : Splits (.app (Qc 0) x) :=
  have hu : YA (u0 x) := ya_u0 hx
  Splits.of_csteps (chain_8Q0 x) (.gYF (.yf0 hu)) (.gGQ (.gqMore (gq_c0 hx) (good_of_ya hu)))
    (fun _ htw => noHnf_yf htw (.yf0 hu))

/-- **9Y**: `Y u r⃗ | s`. -/
theorem splits_9Y {t s : Ctx} (ht : YF t) (hs : Good s) : Splits (.app t s) :=
  Splits.of_csteps (.refl _) (.gYF ht) hs (fun _ htw => noHnf_yf htw ht)

/-- **10Y**: `Y u ⟶δ u W (u W (S u W))`, then `u W | X` (`u` Q-headed) or 4T (`u = T x c`). -/
theorem splits_10Y {u : Ctx} (hu : YA u) : Splits (.app .hole u) := by
  refine Splits.of_fill_steps (fun _ htw => delta_fill htw u) ?_
  have gu : Good u := good_of_ya hu
  cases hu with
  | yaGQ hq =>
    have hW : Good (twinWC u) := .gGQ (.gqMore (.gqMore hq (.s1 gu)) (.s2 gu (.s1 gu)))
    exact Splits.of_csteps (.refl _) (.gGQ (.gqMore hq hW)) (.gGQ (.gqMore (.gqMore hq hW) (.s2 gu hW)))
      (fun _ htw => noHnf_gq_app htw hq _)
  | yaT hx hc =>
    have hW : Good (twinWC _) := .gTF (.tfMore (.tfMore (.tf0 hx hc) (.s1 gu)) (.s2 gu (.s1 gu)))
    exact splits_4T (.tfMore (.tf0 hx hc) hW) (.gTF (.tfMore (.tfMore (.tf0 hx hc) hW) (.s2 gu hW)))

/-- The outcome of one peel of a `Good` context. -/
def Peel (D : Ctx) : Prop :=
  AppliedHoles D ∨ (∃ a, CSteps D (.app .S a) ∧ Good a) ∨ Hnf2 D ∨ Splits D

/-- **The W13 peel**: case analysis on the `Good` derivation (no recursion on the derivation, no term
inversion): 1J, 2S, 3T, 4T, 5Q, 6Q, 7Q, 8Q0, 9Y, 10Y. -/
theorem good_peel {D : Ctx} (h : Good D) : Peel D := by
  cases h with
  | ah h => exact Or.inl h
  | s1 ha => exact Or.inr (Or.inl ⟨_, .refl _, ha⟩)
  | s2 ha hb => exact Or.inr (Or.inr (Or.inl ⟨_, _, .refl _, ha, hb⟩))
  | gGQ h =>
    refine Or.inr (Or.inr ?_)
    cases h with
    | gq1 m hx =>
      cases m with
      | zero => exact Or.inr (splits_8Q0 hx)
      | succ j => exact Or.inl (hnf2_5Q j hx)
    | gqMore ht hr =>
      refine Or.inr ?_
      cases ht with
      | gq1 m hx =>
        cases m with
        | zero => exact splits_7Q0 hx hr
        | succ j => exact splits_6Q j hx hr
      | gqMore ht' hr' => exact splits_7Q ht' hr' hr
  | gTF h =>
    refine Or.inr (Or.inr ?_)
    cases h with
    | tf0 hx hc => exact Or.inl (hnf2_3T hx hc)
    | tfMore ht hr => exact Or.inr (splits_4T ht hr)
  | gYF h =>
    refine Or.inr (Or.inr (Or.inr ?_))
    cases h with
    | yf0 hu => exact splits_10Y hu
    | yfMore ht hr => exact splits_9Y ht hr

-- ## The main induction and the C30 counterexample

/-- **Every Good context's two twin fillings agree at every finite INF depth.** Induction on `n`; the case is read off
the `Good` derivation by `good_peel` (no case split on hnf versus no-hnf, no `Classical`). -/
theorem good_infAgree : ∀ n D, Good D → InfAgree n (fill D twin₁) (fill D twin₂) := by
  intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih =>
    intro D hD
    rcases good_peel hD with h | ⟨a, hs, ha⟩ | ⟨a, b, hs, ha, hb⟩ | ⟨E, c, hs, hE, hc, hN⟩
    · exact InfAgree.of_joinable (twin_fill_joinable D h) _
    · exact InfAgree.hnf1 (hs.fill twin₁) (hs.fill twin₂) (ih a ha)
    · exact InfAgree.hnf2 (hs.fill twin₁) (hs.fill twin₂) (ih a ha) (ih b hb)
    · exact InfAgree.split (hs _ isTwin₁) (hs _ isTwin₂) (hN _ isTwin₁) (hN _ isTwin₂) (ih E hE) (ih c hc)

end TwinInf

open TwinInf in
/-- **`t₁ = C₀[twin₁]` and `t₂ = C₀[twin₂]` agree at every finite INF depth**: `C₀` reduces in five S-steps to the Good
context `Droot`, whose fillings agree by `good_infAgree`; `InfAgree.back` transports this to `t₁`, `t₂`. -/
theorem twin_ctx_infAgree (n : Nat) : InfAgree n t₁ t₂ :=
  InfAgree.back (root_chain.fill twin₁) (root_chain.fill twin₂) n (good_infAgree n Droot root_good)

open TwinInf in
/-- **`C₀` is not certified**: a certified context joins the twins (`twin_certified_joinable`), and `t₁`, `t₂` do not
join (`twin_ctx_not_joinable`). Branch (a) of C32's dichotomy fails for `C₀` (kernel-checked, no INF link). -/
theorem twin_ctx_not_certified : ¬ Certified C₀ :=
  fun h => twin_ctx_not_joinable (twin_certified_joinable h)

open TwinInf in
/-- `t₁` and `t₂` have no head normal form: `C₀` reaches the `YF` context `Droot` (`root_chain`), whose fillings are in
the head cycle (`noHnf_yf`); `NoHnf` passes back along the reduction (`NoHnf.of_joinable`, K-free). -/
theorem twin_ctx_noHnf {tw : Term} (htw : IsTwin tw) : NoHnf (fill C₀ tw) := by
  have hu : GQ (.app (Qc 0) (Qc 1)) := .gq1 0 (.qblk 1)
  have hY : YF Droot := .yfMore (.yf0 (.yaGQ hu)) (.gGQ (.gq1 1 (.qgq hu)))
  exact NoHnf.of_joinable (kFree_fill htw.kFree C₀) (noHnf_yf htw hY)
    ⟨fill Droot tw, Steps.refl _, root_chain.fill tw⟩

/-- **The C30 counterexample (kernel part).** `t₁ = S S S (S (S (S twin₁))) (S (S S))` and
`t₂ = S S S (S (S (S twin₂))) (S (S S))` have no common reduct (`twin_ctx_not_joinable`, the tree-automaton
certificate; by confluence they are not convertible), yet they agree at every finite INF depth (`twin_ctx_infAgree`).
The step from `∀ n, InfAgree n t₁ t₂` to `INF(t₁) = INF(t₂)` is paper-level (Waldmann's top-termination and the
uniqueness of infinitary normal forms; see `InfAgree`'s module docstring), so C30 ("INF-equal ⟹ convertible") is refuted
modulo that link. In finite terms: the procedure "search for a common reduct in parallel with a finite-depth `InfAgree`
difference" does not halt on `(t₁, t₂)`. -/
theorem c30_counterexample : ¬ Joinable t₁ t₂ ∧ ∀ n, InfAgree n t₁ t₂ :=
  ⟨twin_ctx_not_joinable, twin_ctx_infAgree⟩
