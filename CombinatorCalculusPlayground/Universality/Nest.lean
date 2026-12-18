import CombinatorCalculusPlayground.Universality.Latent

/-!
# Stage 554: the nesting potential of an inert atom (`Nest`) — pinned from the Stage 551 (R81) prototype

A marked term (`Ctx`: hole | S | app, `Twins.lean`) stands for an S-term with an inert atom at its holes (`CStep`,
`Latent.lean`, never inspects a hole). `NestLe C n` says some hole occurs with at most `n` argument edges on its path
from the root (function edges are free): `nest(hole) = 0`, `nest(S) = ∞`, `nest(f x) = min(nest f, nest x + 1)`.
Purely syntactic: no hypotheses.

* `NestLe.mono`        : `NestLe C m → m ≤ n → NestLe C n`.
* `CStep.nestLe`       : one S step anywhere never increases the nest (`CSteps.nestLe` for paths).
* `nestLe_hnf2`        : an S-headed arity-2 node at nest `n+1` has a child at nest `≤ n`.
* `nestLe_zero_iff`    : nest 0 ⟺ the hole is the head of the spine.
* head steps on marked terms (`HStep`, `HSteps`, shared with `C92.lean`) and `HSteps.toCSteps`.
* the F family: `F m n = B^m c (B^n c) S` (B = S S, c = S B B) head-reduces to `S (F (m-1) n) _` (1 ≤ m) and
  `F 0 n` to `S (F n (n+1)) _`; `P0 = S (S (S S)) (S (S S)) (S S) S` head-reduces to `F 0 0` in one step
  (`P0_F`), and `infinite_ppath` (reviewer's addition, R81 review): the p-path from `(0, 0)` is infinite.

All results [kernel]. Source: `probes/prototypes/stage551/lean/Nest.lean` (R81) and the reviewer's
`review_r81/r81rev/Nest_copy.lean` (`pit`, `pit_le`, `infinite_ppath`, the two nest controls); the `P0_F` docstring
is corrected to one head step (R81 review n1).
-/

set_option autoImplicit false

namespace Nest
open Ctx

def NestLe : Ctx → Nat → Prop
  | .hole, _ => True
  | .S, _ => False
  | .app f _, 0 => NestLe f 0
  | .app f x, n + 1 => NestLe f (n + 1) ∨ NestLe x n

theorem NestLe.succ : ∀ (C : Ctx) (n : Nat), NestLe C n → NestLe C (n + 1)
  | .hole, _, _ => trivial
  | .S, _, h => h
  | .app f x, 0, h => Or.inl (NestLe.succ f 0 h)
  | .app f x, n + 1, h => by
      rcases h with h | h
      · exact Or.inl (NestLe.succ f (n + 1) h)
      · exact Or.inr (NestLe.succ x n h)

theorem NestLe.mono {C : Ctx} {m n : Nat} (h : NestLe C m) (hmn : m ≤ n) : NestLe C n := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact NestLe.succ _ _ ih

/-- The head part `f` of an application: `NestLe f n → NestLe (app f x) n`. -/
theorem NestLe.appL {f : Ctx} (x : Ctx) : ∀ {n : Nat}, NestLe f n → NestLe (app f x) n
  | 0, h => h
  | _ + 1, h => Or.inl h

/-- An argument: `NestLe x n → NestLe (app f x) (n + 1)`. -/
theorem NestLe.appR (f : Ctx) {x : Ctx} {n : Nat} (h : NestLe x n) : NestLe (app f x) (n + 1) := Or.inr h

/-- `S a b c` at nest `n` means `n = m + 1` and one of `a, b, c` is at nest `≤ m`. -/
theorem NestLe.redex {a b c : Ctx} : ∀ {n : Nat}, NestLe (app (app (app S a) b) c) n →
    ∃ m, n = m + 1 ∧ (NestLe a m ∨ NestLe b m ∨ NestLe c m)
  | 0, h => h.elim
  | m + 1, h => by
      refine ⟨m, rfl, ?_⟩
      rcases h with h | h
      · rcases h with h | h
        · rcases h with h | h
          · exact h.elim
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- **Nest monotonicity**: an S step anywhere never increases the nest of the inert atom. -/
theorem CStep.nestLe {C D : Ctx} (s : CStep C D) : ∀ {n : Nat}, NestLe C n → NestLe D n := by
  induction s with
  | S_red a b c =>
      intro n h
      obtain ⟨m, rfl, h | h | h⟩ := NestLe.redex h
      · -- `a` becomes the head: its nest drops by one
        exact NestLe.appL _ (NestLe.appL _ (NestLe.succ _ _ h))
      · -- `b` heads the argument `b c`
        exact NestLe.appR _ (NestLe.appL _ h)
      · -- one copy of `c` stays an argument of the spine
        exact NestLe.appL _ (NestLe.appR _ h)
  | appL s ih =>
      intro n h
      cases n with
      | zero => exact ih h
      | succ n =>
          rcases h with h | h
          · exact Or.inl (ih h)
          · exact Or.inr h
  | appR s ih =>
      intro n h
      cases n with
      | zero => exact h
      | succ n =>
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (ih h)

theorem CSteps.nestLe {C D : Ctx} (s : CSteps C D) {n : Nat} (h : NestLe C n) : NestLe D n := by
  induction s with
  | refl => exact h
  | tail s _ ih => exact ih (CStep.nestLe s h)

/-- **Strict descent at an hnf node**: an S-headed arity-2 node at nest `n + 1` has a child at nest `≤ n`. -/
theorem nestLe_hnf2 {p q : Ctx} {n : Nat} (h : NestLe (app (app S p) q) (n + 1)) : NestLe p n ∨ NestLe q n := by
  rcases h with (h | h) | h
  · exact h.elim
  · exact Or.inl h
  · exact Or.inr h

theorem nestLe_hnf1 {p : Ctx} {n : Nat} (h : NestLe (app S p) (n + 1)) : NestLe p n := by
  rcases h with h | h
  · exact h.elim
  · exact h

/-- The head of the spine. -/
def headOf : Ctx → Ctx
  | .app f _ => headOf f
  | C => C

/-- **Nest 0 is a hole at the head.** -/
theorem nestLe_zero_iff : ∀ C : Ctx, NestLe C 0 ↔ headOf C = hole
  | .hole => by simp [NestLe, headOf]
  | .S => by simp [NestLe, headOf]
  | .app f _ => by simpa [NestLe, headOf] using nestLe_zero_iff f

-- ## The F family (an infinite p-path; Lemma N fails at `P0 y`)

def B : Ctx := app S S
def c : Ctx := app (app S B) B
def Bp : Nat → Ctx → Ctx
  | 0, x => x
  | k + 1, x => app B (Bp k x)
def F (m n : Nat) : Ctx := app (app (Bp m c) (Bp n c)) S
def P0 : Ctx := app (app (app (app S (app S (app S S))) (app S (app S S))) (app S S)) S

/-- Head steps (S-redex at the head of the spine). -/
inductive HStep : Ctx → Ctx → Prop
  | S_red (a b x : Ctx) : HStep (app (app (app S a) b) x) (app (app a x) (app b x))
  | appL {f f' : Ctx} (x : Ctx) : HStep f f' → HStep (app f x) (app f' x)

inductive HSteps : Ctx → Ctx → Prop
  | refl (C : Ctx) : HSteps C C
  | tail {C D E : Ctx} : HStep C D → HSteps D E → HSteps C E

theorem HSteps.trans {C D E : Ctx} (h₁ : HSteps C D) (h₂ : HSteps D E) : HSteps C E := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem HStep.toCStep {C D : Ctx} (h : HStep C D) : CStep C D := by
  induction h with
  | S_red a b x => exact CStep.S_red a b x
  | appL x _ ih => exact CStep.appL ih

theorem HSteps.toCSteps {C D : Ctx} (h : HSteps C D) : CSteps C D := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (HStep.toCStep s) ih

/-- `F (m+1) (n+1) ⟶h⁴ S (F m (n+1)) (B^n c S (F m (n+1)))`. -/
theorem F_succ (m n : Nat) :
    HSteps (F (m + 1) (n + 1)) (app (app S (F m (n + 1))) (app (app (Bp n c) S) (F m (n + 1)))) :=
  .tail (.appL _ (.S_red S (Bp m c) (Bp (n + 1) c))) <|
  .tail (.S_red (Bp (n + 1) c) (app (Bp m c) (Bp (n + 1) c)) S) <|
  .tail (.appL _ (.S_red S (Bp n c) S)) <|
  .tail (.S_red S (app (Bp n c) S) (F m (n + 1))) <| .refl _

/-- `F 0 n ⟶h⁵ S (F n (n+1)) (B^n c S (F n (n+1)))`. -/
theorem F_zero (n : Nat) :
    HSteps (F 0 n) (app (app S (F n (n + 1))) (app (app (Bp n c) S) (F n (n + 1)))) :=
  .tail (.appL _ (.S_red B B (Bp n c))) <|
  .tail (.appL _ (.S_red S (Bp n c) (app B (Bp n c)))) <|
  .tail (.S_red (app B (Bp n c)) (app (Bp n c) (app B (Bp n c))) S) <|
  .tail (.appL _ (.S_red S (Bp n c) S)) <|
  .tail (.S_red S (app (Bp n c) S) (F n (n + 1))) <| .refl _

/-- `P0 ⟶h F 0 0` (one head step, at the head of the spine). -/
theorem P0_F : HSteps P0 (F 0 0) :=
  .tail (.appL _ (.S_red (app S (app S S)) (app S (app S S)) (app S S))) <| .refl _

/-- The p-path successor of `(m, n)`. -/
def pnext : Nat × Nat → Nat × Nat
  | (m + 1, n) => (m, n)
  | (0, n) => (n, n + 1)

/-- Every term of the p-path (iterating `pnext` from `(0, 0)`) is some `F m n` with `m ≤ n`, and head-reduces to
an arity-2 hnf whose first component is the next one: **an infinite p-path** from `P0`. -/
theorem F_step : ∀ m n : Nat, m ≤ n → ∃ q, HSteps (F m n) (app (app S (F (pnext (m, n)).1 (pnext (m, n)).2)) q)
  | 0, n, _ => ⟨_, F_zero n⟩
  | m + 1, 0, h => absurd h (by omega)
  | m + 1, n + 1, _ => ⟨_, F_succ m n⟩

theorem pnext_le : ∀ m n : Nat, m ≤ n → (pnext (m, n)).1 ≤ (pnext (m, n)).2
  | 0, n, _ => by simp [pnext]
  | m + 1, n, h => by simp [pnext]; omega

/-- iterates of `pnext` from `(0, 0)`. -/
def pit : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => pnext (pit k)

theorem pit_le : ∀ k : Nat, (pit k).1 ≤ (pit k).2
  | 0 => Nat.le_refl 0
  | k + 1 => pnext_le _ _ (pit_le k)

/-- **The p-path from `(0, 0)` is infinite** (reviewer's addition, R81): every iterate is some `F m n` (`m ≤ n`)
head-reducing to `S (F next) _`. -/
theorem infinite_ppath (k : Nat) :
    ∃ q, HSteps (F (pit k).1 (pit k).2) (app (app S (F (pit (k + 1)).1 (pit (k + 1)).2)) q) :=
  F_step _ _ (pit_le k)

/-- control: `P0 □` has nest `≤ 1` ... -/
theorem nest_P0_le1 : NestLe (app P0 hole) 1 := Or.inr trivial

/-- ... and not `≤ 0` (the hole is not the head). -/
theorem nest_P0_not0 : ¬ NestLe (app P0 hole) 0 := by simp [NestLe, P0]

end Nest
