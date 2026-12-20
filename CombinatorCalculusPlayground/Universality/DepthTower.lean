import CombinatorCalculusPlayground.Universality.ADepth

/-!
# Stage 559: the R86 tower t_k — Theorem U (certificate form: `DepthLE (tk k) (k + 2)`), the root's period, Theorem L

Promoted from the Stage 557 (R86) Lean prototype (untracked) in the R86 reviewer's choice-free version (R86 review;
nit 2 — stale title and duplicated `period34` bullet — fixed here). Report: `docs/rta97-r86-depth-2026-12-19.md`
(§2.2, §3.4, §6). Certificates are the shared `ADepth.CertItem` /
`ADepth.DepthLE` over kernel terms (`ADepth.lean`); size is the kernel's `leafCount`.

The family (R86 §2.2): Y₀ = S (S S), Y_{j+1} = S S Y_j, D_j = Y_j S, t_k = S (S S S S) (S S) D_k, G = S S D_k,
H = G G, B = S (S G) H, node k j = D_j H B.

* `t1_le3 : DepthLE (tk 1) 3`, `t2_le4`, `t3_le5`, `t4_le6` — explicit item paths, by `decide +kernel` (`pathB`).
* **`theoremU`** — `DepthLE (tk k) (k + 2)` for every k ≥ 1 (Theorem U [kernel, certificate form]; the reading
  adepth(t_k) ≤ k + 2 is [paper], adepth not being defined in Lean), uniform proof via the macro rules
  (`rootS`, `ruleF`, `ruleD`, `ruleD0`), `phaseA`, `phaseB`, `root_GHB`, `st_Y`, `st_D`.
* `period` — the root's period (R86 §3.4): G B_n B_{n+1} r⃗ ⟶h* G B_{n+1} B_{n+2} (s⃗ ++ r⃗) for every k, n, r⃗
  (`unfoldU`, `stepH`, `unfoldUH`, `chainG`, `chainSG`); r⃗ is never consumed.
* `unfoldU34` — the same unfolding with states: every entry it leaves is in BEKW state 34 when st y is 23 or 34
  (`Good`, `good23`, `good34`, `st_BB`: st B₀ = 24, st B_{m+1} = 23).
* `period34` — `period` with states: for k ≥ 1 every entry of s⃗ is in BEKW state 34, and s⃗ ≠ [] (`unfoldUH34`,
  `chainG34`, `chainSG34`; named pieces `bk`, `Mk`, `Zk`, `Mp`, `Vk`, `Pb`, `Qb`, `c1`).
* `root34` — t_k ⟶h* G B₀ B₁ r⃗₀ with every entry of r⃗₀ in state 34 (k ≥ 1; `phaseA34`, `phaseB34`).
* `configs`, **`lowerL`** — Theorem L's glue: every head reduct of t_k is followed by one whose bottom-p argument has
  state 34, for every p. So every permanent item of t_k has no hnf and (with `cert_root`, `ADepth.certItem_perm`:
  t_k has a permanent item) adepth(t_k) ≥ 2 [paper glue, R86 §3.4]. This is the R86 reviewer's choice-free proof
  (the reviewer's `lowerL'`); the prototype's `lowerL` depended on choice (via `omega`).

* **`theoremL`** (Stage 559) — Theorem L in certificate form [kernel]: for k ≥ 1, `¬ DepthLE (tk k) d` for d ≤ 1.
  Every certified item of t_k is in state 34 (`certItem_st`: `ADepth.certItem_perm` keeps it at a fixed bottom
  position, `lowerL` finds state 34 there), hence has no hnf (`certItem_noHnf`), and t_k itself has none
  (`noHnf_tk`). With `theoremU`, the certified depth of t_k lies in [2, k + 2]. (The adepth reading, adepth(t_k) ≥ 2,
  stays [paper] only because adepth itself has no Lean definition: "a permanent item, in the head-reduction sense,
  is a `CertItem`" already follows from existing lemmas — `CertItem` asks only for a `NoHnf` prefix, which
  `NoHnf.of_headSeq` (`HeadNorm.lean`: K-free and every head reduct of spine ≥ 3) supplies; Stage 559 review n2.)
* `control_pathB` — negative controls: two bad item paths for t₂ are rejected by `pathB`.

Hypotheses: `1 ≤ k` only (`theoremU`, `period34`, `root34`, `lowerL`); it is met at every k ≥ 1, e.g. `t1_le3` is
`theoremU`'s statement at k = 1 checked independently by kernel evaluation. No hypothesis structures.
All results [kernel]; axioms ⊆ [propext, Quot.sound] (pinned in `Audit.lean`).
-/

set_option autoImplicit false

namespace DepthTower
open Term ADepth

-- ## The tower family (R86 §2.2)

def Y : Nat → Term
  | 0 => app S (app S S)
  | j + 1 => ap2 S S (Y j)
def D (j : Nat) : Term := app (Y j) S
def tk (k : Nat) : Term := app (ap2 S (app (ap2 S S S) S) (app S S)) (D k)
def G (k : Nat) : Term := ap2 S S (D k)
def Hh (k : Nat) : Term := app (G k) (G k)
def B (k : Nat) : Term := ap2 S (app S (G k)) (Hh k)
def node (k j : Nat) : Term := ap2 (D j) (Hh k) (B k)

/-- adepth(t₁) ≤ 3 (certificate form): t₁ ∋ D₁ H B ∋ D₀ H B ∋ B (hnf). Steps / indices from the R86 probe's path
search (untracked prototype output; R86 report §2.2). -/
theorem t1_le3 : DepthLE (tk 1) 3 :=
  pathB_sound [(44, 4, node 1 1), (3, 4, node 1 0), (8, 4, B 1)] (tk 1) 0 (by decide +kernel)

/-- adepth(t₂) ≤ 4: t₂ ∋ D₂ H B ∋ D₁ H B ∋ D₀ H B ∋ B (hnf). -/
theorem t2_le4 : DepthLE (tk 2) 4 :=
  pathB_sound [(59, 4, node 2 2), (3, 4, node 2 1), (3, 4, node 2 0), (8, 4, B 2)] (tk 2) 0 (by decide +kernel)

/-- adepth(t₃) ≤ 5. -/
theorem t3_le5 : DepthLE (tk 3) 5 :=
  pathB_sound [(74, 4, node 3 3), (3, 4, node 3 2), (3, 4, node 3 1), (3, 4, node 3 0), (8, 4, B 3)] (tk 3) 0
    (by decide +kernel)

/-- adepth(t₄) ≤ 6. -/
theorem t4_le6 : DepthLE (tk 4) 6 :=
  pathB_sound [(89, 4, node 4 4), (3, 4, node 4 3), (3, 4, node 4 2), (3, 4, node 4 1), (3, 4, node 4 0),
    (8, 4, B 4)] (tk 4) 0 (by decide +kernel)

/-- (Stage 559 review n4) negative controls for `pathB`, the R86 prototype's expected-to-fail `control_bad` /
`control_bad2`: t₂'s path with one item step skipped (`node 2 1` then `B 2` directly), and with the wrong argument
index 3 at the first step, are both rejected. -/
theorem control_pathB :
    pathB (tk 2) [(59, 4, node 2 2), (3, 4, node 2 1), (8, 4, B 2)] 0 = false ∧
    pathB (tk 2) [(59, 3, node 2 2), (3, 4, node 2 1), (3, 4, node 2 0), (8, 4, B 2)] 0 = false := by
  decide +kernel


-- ## Theorem U for every k ≥ 1 (R86 §2.2): DepthLE (tk k) (k + 2)

theorem ruleF (x a b : Term) (r : List Term) :
    HeadSteps (apps (ap2 S S x) (a :: b :: r)) (apps a (b :: ap2 x a b :: r)) :=
  (rootS S x a (b :: r)).trans (rootS a (app x a) b r)

theorem ruleD (j : Nat) (a b : Term) (r : List Term) :
    HeadSteps (apps (D (j + 1)) (a :: b :: r)) (apps a (b :: ap2 (D j) a b :: r)) :=
  (rootS S (Y j) S (a :: b :: r)).trans (ruleF (D j) a b r)

theorem ruleD0 (a b : Term) (r : List Term) :
    HeadSteps (apps (D 0) (a :: b :: r)) (apps a (ap2 a (app S a) b :: app b (ap2 a (app S a) b) :: r)) :=
  (rootS (app S S) S a (b :: r)).trans <| (rootS S a (app S a) (b :: r)).trans <|
    (rootS (app S a) (app a (app S a)) b r).trans (rootS a b (ap2 a (app S a) b) r)

/-- phase (A): the counter of the root's own spine runs down. -/
theorem phaseA (k : Nat) : ∀ i (r : List Term), ∃ r', HeadSteps (apps (D i) (G k :: Hh k :: r))
    (apps (D 0) (G k :: Hh k :: r')) := by
  intro i
  induction i with
  | zero => intro r; exact ⟨r, .refl _⟩
  | succ i ih =>
      intro r
      let X := ap2 (D i) (G k) (Hh k)
      obtain ⟨r', h'⟩ := ih (ap2 (D k) (G k) X :: ap2 (D k) X (ap2 (D k) (G k) X) :: ap2 (D k) (Hh k) X :: r)
      refine ⟨r', ?_⟩
      exact (ruleD i (G k) (Hh k) r).trans <| (ruleF (D k) (Hh k) X r).trans <|
        (ruleF (D k) (G k) X (ap2 (D k) (Hh k) X :: r)).trans <|
        (ruleF (D k) X (ap2 (D k) (G k) X) (ap2 (D k) (Hh k) X :: r)).trans h'

/-- phase (B): the same with `S G` in place of `G`. -/
theorem phaseB (k : Nat) : ∀ i (c : Term) (r : List Term), ∃ c' r',
    HeadSteps (apps (D i) (app S (G k) :: Hh k :: c :: r)) (apps (D 0) (app S (G k) :: Hh k :: c' :: r')) := by
  intro i
  induction i with
  | zero => intro c r; exact ⟨c, r, .refl _⟩
  | succ i ih =>
      intro c r
      let W := ap2 (D i) (app S (G k)) (Hh k)
      obtain ⟨c', r', h'⟩ := ih (app (Hh k) W) (ap2 (D k) W (app (Hh k) W) :: c :: r)
      refine ⟨c', r', ?_⟩
      exact (ruleD i (app S (G k)) (Hh k) (c :: r)).trans <|
        (rootS (G k) (Hh k) W (c :: r)).trans <|
        (ruleF (D k) W (app (Hh k) W) (c :: r)).trans h'

/-- the root reaches the configuration `G H B r⃗`. -/
theorem root_GHB (k : Nat) : ∃ r, HeadSteps (tk k) (apps (G k) (Hh k :: B k :: r)) := by
  -- (T): t_k ⟶h⁴ D_k G (G G)
  have hT : HeadSteps (tk k) (apps (D k) [G k, Hh k]) :=
    (rootS (app (ap2 S S S) S) (app S S) (D k) []).trans <| (rootS S S S (D k :: G k :: [])).trans <|
      (rootS S (app S S) (D k) (G k :: [])).trans (rootS (D k) (G k) (G k) [])
  obtain ⟨r1, hA⟩ := phaseA k k []
  -- (M)
  let M0 := ap2 (G k) (app S (G k)) (Hh k)
  let Z := ap2 (D k) (app S (G k)) (Hh k)
  have hM : HeadSteps (apps (D 0) (G k :: Hh k :: r1))
      (apps (D k) (app S (G k) :: Hh k :: app (Hh k) Z :: ap2 (D k) Z (app (Hh k) Z) :: app (Hh k) M0 ::
        ap2 (D k) M0 (app (Hh k) M0) :: r1)) :=
    (ruleD0 (G k) (Hh k) r1).trans <| (ruleF (D k) M0 (app (Hh k) M0) r1).trans <|
      (ruleF (D k) (app S (G k)) (Hh k) (app (Hh k) M0 :: ap2 (D k) M0 (app (Hh k) M0) :: r1)).trans <|
      (rootS (G k) (Hh k) Z (app (Hh k) M0 :: ap2 (D k) M0 (app (Hh k) M0) :: r1)).trans <|
      (ruleF (D k) Z (app (Hh k) Z) (app (Hh k) M0 :: ap2 (D k) M0 (app (Hh k) M0) :: r1))
  obtain ⟨c', r3, hB⟩ := phaseB k k (app (Hh k) Z) (ap2 (D k) Z (app (Hh k) Z) :: app (Hh k) M0 ::
        ap2 (D k) M0 (app (Hh k) M0) :: r1)
  -- (B0)
  let M' := ap2 (app S (G k)) (app S (app S (G k))) (Hh k)
  let V := app M' (app (Hh k) M')
  let P' := ap2 (D k) (G k) M'
  refine ⟨P' :: ap2 (D k) M' P' :: V :: ap2 (D k) (app (Hh k) M') V :: c' :: r3, ?_⟩
  exact hT.trans <| hA.trans <| hM.trans <| hB.trans <|
    (ruleD0 (app S (G k)) (Hh k) (c' :: r3)).trans <|
    (rootS (G k) M' (app (Hh k) M') (c' :: r3)).trans <|
    (ruleF (D k) (app (Hh k) M') V (c' :: r3)).trans <|
    (ruleF (D k) (G k) M' (V :: ap2 (D k) (app (Hh k) M') V :: c' :: r3)).trans <|
    (ruleF (D k) M' P' (V :: ap2 (D k) (app (Hh k) M') V :: c' :: r3)).trans <|
    (rootS (G k) (app S (app S (G k))) (Hh k) (P' :: ap2 (D k) M' P' :: V :: ap2 (D k) (app (Hh k) M') V :: c' :: r3))

theorem kfree_Y : ∀ j, KFree (Y j)
  | 0 => .app .S (.app .S .S)
  | j + 1 => .app (.app .S .S) (kfree_Y j)

theorem kfree_D (j : Nat) : KFree (D j) := .app (kfree_Y j) .S

theorem st_Y : ∀ j, HnfAut.st (Y (j + 1)) = 13
  | 0 => by decide
  | j + 1 => by
      show HnfAut.d (HnfAut.d (HnfAut.st S) (HnfAut.st S)) (HnfAut.st (Y (j + 1))) = 13
      rw [st_Y j]; decide

theorem st_D (k : Nat) (hk : 1 ≤ k) : HnfAut.st (D k) = 13 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show HnfAut.d (HnfAut.st (Y (j + 1))) (HnfAut.st S) = 13
  rw [st_Y j]; decide

theorem noHnf_HB (k : Nat) (hk : 1 ≤ k) : NoHnf (app (Hh k) (B k)) := by
  have kd := kfree_D k
  refine HnfAut.noHnf_of_st (.app (.app (.app (.app .S .S) kd) (.app (.app .S .S) kd))
    (.app (.app .S (.app .S (.app (.app .S .S) kd))) (.app (.app (.app .S .S) kd) (.app (.app .S .S) kd)))) ?_
  show HnfAut.d (HnfAut.d (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))) (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))))
    (HnfAut.d (HnfAut.d 0 (HnfAut.d 0 (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k)))))
      (HnfAut.d (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))) (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))))) = 34
  rw [st_D k hk]; decide

theorem cert_root (k : Nat) (hk : 1 ≤ k) : CertItem (tk k) (node k k) := by
  obtain ⟨r, h⟩ := root_GHB k
  exact ⟨app (Hh k) (B k), r, h.trans (ruleF (D k) (Hh k) (B k) r), noHnf_HB k hk⟩

theorem cert_step (k j : Nat) (hk : 1 ≤ k) : CertItem (node k (j + 1)) (node k j) :=
  ⟨app (Hh k) (B k), [], ruleD j (Hh k) (B k) [], noHnf_HB k hk⟩

theorem st_E (k : Nat) (hk : 1 ≤ k) :
    HnfAut.st (apps S [Hh k, ap2 (D k) (G k) (app S (Hh k)),
      ap2 (D k) (app S (Hh k)) (ap2 (D k) (G k) (app S (Hh k)))]) = 34 := by
  simp only [apps, Hh, G, ap2, HnfAut.st, st_D k hk]
  decide

theorem cert_last (k : Nat) (hk : 1 ≤ k) : CertItem (node k 0) (B k) := by
  let M := ap2 (Hh k) (app S (Hh k)) (B k)
  let P := ap2 (D k) (G k) M
  let P' := ap2 (D k) (G k) (app S (Hh k))
  let Q' := ap2 (D k) (app S (Hh k)) P'
  refine ⟨apps S [Hh k, P', Q'], [P, ap2 (D k) M P, app (B k) M], ?_, ?_⟩
  · exact (ruleD0 (Hh k) (B k) []).trans <|
      (ruleF (D k) (G k) M (app (B k) M :: [])).trans <|
      (ruleF (D k) M P (app (B k) M :: [])).trans <|
      (ruleF (D k) (G k) (app S (Hh k)) (B k :: P :: ap2 (D k) M P :: app (B k) M :: [])).trans <|
      (ruleF (D k) (app S (Hh k)) P' (B k :: P :: ap2 (D k) M P :: app (B k) M :: []))
  · have kd := kfree_D k
    have kG : KFree (G k) := .app (.app .S .S) kd
    have kH : KFree (Hh k) := .app kG kG
    have kSH : KFree (app S (Hh k)) := .app .S kH
    have kP' : KFree P' := .app (.app kd kG) kSH
    exact HnfAut.noHnf_of_st (.app (.app (.app .S kH) kP') (.app (.app kd kSH) kP')) (st_E k hk)

theorem node_depth (k : Nat) (hk : 1 ≤ k) : ∀ j, DepthLE (node k j) (j + 1)
  | 0 => .item (cert_last k hk) (.hnf (.refl _) (by simp [B, ap2, spineLength]))
  | j + 1 => .item (cert_step k j hk) (node_depth k hk j)

/-- **Theorem U** (R86 §2.2) as a certificate: for every k ≥ 1, `DepthLE (tk k) (k + 2)`. -/
theorem theoremU (k : Nat) (hk : 1 ≤ k) : DepthLE (tk k) (k + 2) :=
  .item (cert_root k hk) (node_depth k hk k)


-- ## The root's period (R86 §3.3), locality part: G B_n B_{n+1} r⃗ ⟶h* G B_{n+1} B_{n+2} s⃗ r⃗ (r⃗ untouched)

def BB (k : Nat) : Nat → Term
  | 0 => Hh k
  | m + 1 => ap2 S (app S (G k)) (BB k m)

theorem unfold1 (k m : Nat) (y c : Term) (r : List Term) :
    HeadSteps (apps (BB k (m + 1)) (y :: c :: r))
      (apps (BB k m) (y :: app y (app (BB k m) y) :: ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y)) :: c :: r)) :=
  (rootS (app S (G k)) (BB k m) y (c :: r)).trans <|
  (rootS (G k) y (app (BB k m) y) (c :: r)).trans <|
  (ruleF (D k) (app (BB k m) y) (app y (app (BB k m) y)) (c :: r))

/-- (U): B_m y c r⃗ ⟶h* H y z⃗ c r⃗. -/
theorem unfoldU (k : Nat) : ∀ (m : Nat) (y c : Term) (r : List Term), ∃ zs : List Term,
    HeadSteps (apps (BB k m) (y :: c :: r)) (apps (Hh k) (y :: (zs ++ c :: r))) := by
  intro m
  induction m with
  | zero => intro y c r; exact ⟨[], .refl _⟩
  | succ m ih =>
      intro y c r
      obtain ⟨zs, h⟩ := ih y (app y (app (BB k m) y)) (ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y)) :: c :: r)
      refine ⟨zs ++ [app y (app (BB k m) y), ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y))], ?_⟩
      have e : (zs ++ [app y (app (BB k m) y), ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y))]) ++ c :: r
          = zs ++ (app y (app (BB k m) y) :: ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y)) :: c :: r) := by
        simp
      rw [e]
      exact (unfold1 k m y c r).trans h

/-- H y z⃗ ⟶h² y (D_k G y) (D_k y (D_k G y)) z⃗. -/
theorem stepH (k : Nat) (y : Term) (z : List Term) :
    HeadSteps (apps (Hh k) (y :: z)) (apps y (ap2 (D k) (G k) y :: ap2 (D k) y (ap2 (D k) (G k) y) :: z)) :=
  (ruleF (D k) (G k) y z).trans (ruleF (D k) y (ap2 (D k) (G k) y) z)

/-- B_m y c r⃗ ⟶h* y P Q z⃗ c r⃗ (unfold, then H). -/
theorem unfoldUH (k m : Nat) (y c : Term) (r : List Term) : ∃ zs : List Term,
    HeadSteps (apps (BB k m) (y :: c :: r))
      (apps y (ap2 (D k) (G k) y :: ap2 (D k) y (ap2 (D k) (G k) y) :: (zs ++ c :: r))) := by
  obtain ⟨zs, h⟩ := unfoldU k m y c r
  exact ⟨zs, h.trans (stepH k y (zs ++ c :: r))⟩

/-- the D_j G b chain (b = B_{n+1}). -/
theorem chainG (k n : Nat) : ∀ (j : Nat) (w : List Term), ∃ s : List Term,
    HeadSteps (apps (D j) (G k :: BB k (n + 1) :: w)) (apps (D 0) (G k :: BB k (n + 1) :: (s ++ w))) := by
  intro j
  induction j with
  | zero => intro w; exact ⟨[], .refl _⟩
  | succ j ih =>
      intro w
      obtain ⟨zs, hU⟩ := unfoldUH k (n + 1) (ap2 (D j) (G k) (BB k (n + 1)))
        (ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1)))) w
      have h1 := (ruleD j (G k) (BB k (n + 1)) w).trans <|
        (ruleF (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1))) w).trans hU
      obtain ⟨s, hs⟩ := ih (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1))) ::
        ap2 (D k) (ap2 (D j) (G k) (BB k (n + 1))) (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1)))) ::
        (zs ++ ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1))) :: w))
      refine ⟨s ++ (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1))) ::
        ap2 (D k) (ap2 (D j) (G k) (BB k (n + 1))) (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1)))) ::
        (zs ++ [ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1)))])), ?_⟩
      simp only [List.append_assoc, List.cons_append]
      exact h1.trans hs

/-- the D_i (S G) b chain (b = B_{n+1}). -/
theorem chainSG (k n : Nat) : ∀ (i : Nat) (c : Term) (w : List Term), ∃ c' s,
    HeadSteps (apps (D i) (app S (G k) :: BB k (n + 1) :: c :: w))
      (apps (D 0) (app S (G k) :: BB k (n + 1) :: c' :: (s ++ w))) := by
  intro i
  induction i with
  | zero => intro c w; exact ⟨c, [], .refl _⟩
  | succ i ih =>
      intro c w
      let b := BB k (n + 1)
      let W := ap2 (D i) (app S (G k)) b
      obtain ⟨c', s, hs⟩ := ih (app b W) (ap2 (D k) W (app b W) :: c :: w)
      refine ⟨c', s ++ [ap2 (D k) W (app b W), c], ?_⟩
      simp only [List.append_assoc, List.cons_append]
      exact (ruleD i (app S (G k)) b (c :: w)).trans <| (rootS (G k) b W (c :: w)).trans <|
        (ruleF (D k) W (app b W) (c :: w)).trans hs

/-- **Period lemma (locality)**: G B_n B_{n+1} r⃗ ⟶h* G B_{n+1} B_{n+2} s⃗ r⃗ for some s⃗; r⃗ is never consumed. -/
theorem period (k n : Nat) (r : List Term) : ∃ s : List Term,
    HeadSteps (apps (G k) (BB k n :: BB k (n + 1) :: r)) (apps (G k) (BB k (n + 1) :: BB k (n + 2) :: (s ++ r))) := by
  let b := BB k (n + 1)
  -- G B_n b r → B_n b (D_k B_n b) r → (U, m = n) → b P Q z⃗ … → (U, m = n + 1, y = P) → P P' Q' …
  obtain ⟨z1, h1⟩ := unfoldUH k n b (ap2 (D k) (BB k n) b) r
  obtain ⟨z2, h2⟩ := unfoldUH k (n + 1) (ap2 (D k) (G k) b) (ap2 (D k) b (ap2 (D k) (G k) b)) (z1 ++ ap2 (D k) (BB k n) b :: r)
  obtain ⟨s3, h3⟩ := chainG k n k (ap2 (D k) (G k) (ap2 (D k) (G k) b) ::
      ap2 (D k) (ap2 (D k) (G k) b) (ap2 (D k) (G k) (ap2 (D k) (G k) b)) ::
      (z2 ++ ap2 (D k) b (ap2 (D k) (G k) b) :: (z1 ++ ap2 (D k) (BB k n) b :: r)))
  -- D₀ G b w⃗ ⟶ G M (b M) w⃗ ⟶ M (b M) (D_k M (b M)) w⃗ ⟶ (S G) b Z (b M) … ⟶ G Z (b Z) … ⟶ Z (b Z) (D_k Z (b Z)) …
  let w3 := s3 ++ (ap2 (D k) (G k) (ap2 (D k) (G k) b) ::
      ap2 (D k) (ap2 (D k) (G k) b) (ap2 (D k) (G k) (ap2 (D k) (G k) b)) ::
      (z2 ++ ap2 (D k) b (ap2 (D k) (G k) b) :: (z1 ++ ap2 (D k) (BB k n) b :: r)))
  let M := ap2 (G k) (app S (G k)) b
  let Z := ap2 (D k) (app S (G k)) b
  have h4 := (ruleD0 (G k) b w3).trans <| (ruleF (D k) M (app b M) w3).trans <|
    (ruleF (D k) (app S (G k)) b (app b M :: ap2 (D k) M (app b M) :: w3)).trans <|
    (rootS (G k) b Z (app b M :: ap2 (D k) M (app b M) :: w3)).trans <|
    (ruleF (D k) Z (app b Z) (app b M :: ap2 (D k) M (app b M) :: w3))
  obtain ⟨c5, s5, h5⟩ := chainSG k n k (app b Z) (ap2 (D k) Z (app b Z) :: app b M :: ap2 (D k) M (app b M) :: w3)
  -- D₀ (S G) b c w⃗ ⟶ S G M′ (b M′) c ⟶ G (b M′) V c ⟶ b M′ V (D_k (b M′) V) c ⟶ (U) ⟶ M′ P″ Q″ … ⟶ G b B_{n+2} …
  let w5 := s5 ++ (ap2 (D k) Z (app b Z) :: app b M :: ap2 (D k) M (app b M) :: w3)
  let M' := ap2 (app S (G k)) (app S (app S (G k))) b
  let V := app M' (app b M')
  obtain ⟨z6, h6⟩ := unfoldUH k (n + 1) M' V (ap2 (D k) (app b M') V :: c5 :: w5)
  refine ⟨ap2 (D k) (G k) M' :: ap2 (D k) M' (ap2 (D k) (G k) M') ::
    (z6 ++ V :: ap2 (D k) (app b M') V :: c5 :: (s5 ++ (ap2 (D k) Z (app b Z) :: app b M :: ap2 (D k) M (app b M) ::
      (s3 ++ (ap2 (D k) (G k) (ap2 (D k) (G k) b) ::
        ap2 (D k) (ap2 (D k) (G k) b) (ap2 (D k) (G k) (ap2 (D k) (G k) b)) ::
        (z2 ++ ap2 (D k) b (ap2 (D k) (G k) b) :: (z1 ++ [ap2 (D k) (BB k n) b]))))))), ?_⟩
  simp only [List.append_assoc, List.cons_append]
  exact (ruleF (D k) (BB k n) b r).trans <| h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <|
    (ruleD0 (app S (G k)) b (c5 :: w5)).trans <|
    (rootS (G k) M' (app b M') (c5 :: w5)).trans <|
    (ruleF (D k) (app b M') V (c5 :: w5)).trans <|
    h6.trans (rootS (G k) (app S (app S (G k))) b (ap2 (D k) (G k) M' :: ap2 (D k) M' (ap2 (D k) (G k) M') ::
      (z6 ++ V :: ap2 (D k) (app b M') V :: c5 :: w5)))

-- ## States of the (U) entries (R86 §3.4 (3)), kernel-checked for the inner unfolding

def All34 (l : List Term) : Prop := ∀ e ∈ l, HnfAut.st e = 34

theorem All34.append {l m : List Term} (h₁ : All34 l) (h₂ : All34 m) : All34 (l ++ m) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

theorem st_BB (k : Nat) (hk : 1 ≤ k) : ∀ m, HnfAut.st (BB k m) = 24 ∨ HnfAut.st (BB k m) = 23
  | 0 => by
      left; show HnfAut.d (HnfAut.st (G k)) (HnfAut.st (G k)) = 24
      show HnfAut.d (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))) (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))) = 24
      rw [st_D k hk]; decide
  | m + 1 => by
      right
      show HnfAut.d (HnfAut.d 0 (HnfAut.d 0 (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))))) (HnfAut.st (BB k m)) = 23
      rw [st_D k hk]
      rcases st_BB k hk m with h | h <;> rw [h] <;> decide

/-- the state condition on `y` for the two entries of each (U) level. -/
def Good (sy : Nat) : Prop := ∀ sB, (sB = 24 ∨ sB = 23) →
  HnfAut.d sy (HnfAut.d sB sy) = 34 ∧ HnfAut.d (HnfAut.d 13 (HnfAut.d sB sy)) (HnfAut.d sy (HnfAut.d sB sy)) = 34

theorem good23 : Good 23 := by intro sB h; rcases h with rfl | rfl <;> decide
theorem good34 : Good 34 := by intro sB h; rcases h with rfl | rfl <;> decide

/-- (U) with states: every entry left by the unfolding is in state 34 when `y` is `Good`. -/
theorem unfoldU34 (k : Nat) (hk : 1 ≤ k) : ∀ (m : Nat) (y c : Term) (r : List Term), Good (HnfAut.st y) →
    ∃ zs : List Term, All34 zs ∧ HeadSteps (apps (BB k m) (y :: c :: r)) (apps (Hh k) (y :: (zs ++ c :: r))) := by
  intro m
  induction m with
  | zero => intro y c r _; exact ⟨[], ⟨(fun e he => by cases he), HeadSteps.refl _⟩⟩
  | succ m ih =>
      intro y c r hy
      obtain ⟨zs, hz, h⟩ := ih y (app y (app (BB k m) y))
        (ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y)) :: c :: r) hy
      refine ⟨zs ++ [app y (app (BB k m) y), ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y))], ?_, ?_⟩
      · refine hz.append ?_
        have hg := hy _ (st_BB k hk m)
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hg.1
        · show HnfAut.d (HnfAut.d (HnfAut.st (D k)) (HnfAut.d (HnfAut.st (BB k m)) (HnfAut.st y)))
              (HnfAut.d (HnfAut.st y) (HnfAut.d (HnfAut.st (BB k m)) (HnfAut.st y))) = 34
          rw [st_D k hk]; exact hg.2
      · have e : (zs ++ [app y (app (BB k m) y), ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y))]) ++ c :: r
            = zs ++ (app y (app (BB k m) y) :: ap2 (D k) (app (BB k m) y) (app y (app (BB k m) y)) :: c :: r) := by
          simp
        rw [e]
        exact (unfold1 k m y c r).trans h

-- ## The period with states (R86 §3.4 (3), now kernel-checked): every entry of s⃗_n is in state 34

theorem All34.nil' : All34 [] := fun e he => by cases he

theorem All34.cons' {a : Term} {l : List Term} (ha : HnfAut.st a = 34) (h : All34 l) : All34 (a :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h'
  · exact ha
  · exact h e h'

theorem st_Gk (k : Nat) (hk : 1 ≤ k) : HnfAut.st (G k) = 13 := by
  show HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k)) = 13
  rw [st_D k hk]; decide

theorem st_Dj (j : Nat) : HnfAut.st (D j) = 13 ∨ HnfAut.st (D j) = 14 := by
  rcases j with _ | j
  · right; decide
  · left; exact st_D (j + 1) (by omega)

theorem st_bb (k : Nat) (hk : 1 ≤ k) (n : Nat) : HnfAut.st (BB k (n + 1)) = 23 := by
  rcases st_BB k hk (n + 1) with h | h
  · exfalso
    have : HnfAut.st (BB k (n + 1)) =
        HnfAut.d (HnfAut.d 0 (HnfAut.d 0 (HnfAut.d (HnfAut.d 0 0) (HnfAut.st (D k))))) (HnfAut.st (BB k n)) := rfl
    rw [this, st_D k hk] at h
    rcases st_BB k hk n with h' | h' <;> rw [h'] at h <;> revert h <;> decide
  · exact h

/-- y P_y Q_y with states, after (U). -/
theorem unfoldUH34 (k : Nat) (hk : 1 ≤ k) (m : Nat) (y c : Term) (r : List Term) (hy : HnfAut.st y = 23 ∨ HnfAut.st y = 34) :
    ∃ zs : List Term, All34 zs ∧ HnfAut.st (ap2 (D k) (G k) y) = 34 ∧ HnfAut.st (ap2 (D k) y (ap2 (D k) (G k) y)) = 34 ∧
    HeadSteps (apps (BB k m) (y :: c :: r))
      (apps y (ap2 (D k) (G k) y :: ap2 (D k) y (ap2 (D k) (G k) y) :: (zs ++ c :: r))) := by
  have hg : Good (HnfAut.st y) := by rcases hy with h | h <;> rw [h] <;> first | exact good23 | exact good34
  obtain ⟨zs, hz, h⟩ := unfoldU34 k hk m y c r hg
  refine ⟨zs, hz, ?_, ?_, h.trans (stepH k y (zs ++ c :: r))⟩
  · simp only [ap2, HnfAut.st, st_D k hk, st_Gk k hk]; rcases hy with h | h <;> rw [h] <;> decide
  · simp only [ap2, HnfAut.st, st_D k hk, st_Gk k hk]; rcases hy with h | h <;> rw [h] <;> decide

theorem chainG34 (k : Nat) (hk : 1 ≤ k) (n : Nat) : ∀ (j : Nat) (w : List Term), ∃ s : List Term, All34 s ∧
    HeadSteps (apps (D j) (G k :: BB k (n + 1) :: w)) (apps (D 0) (G k :: BB k (n + 1) :: (s ++ w))) := by
  intro j
  induction j with
  | zero => intro w; exact ⟨[], All34.nil', HeadSteps.refl _⟩
  | succ j ih =>
      intro w
      have hY : HnfAut.st (ap2 (D j) (G k) (BB k (n + 1))) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_bb k hk n]
        rcases st_Dj j with h | h <;> rw [h] <;> decide
      obtain ⟨zs, hz, hP, hQ, hU⟩ := unfoldUH34 k hk (n + 1) (ap2 (D j) (G k) (BB k (n + 1)))
        (ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1)))) w (Or.inr hY)
      have hc : HnfAut.st (ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1)))) = 34 := by
        simp only [ap2, HnfAut.st, st_D k hk, st_bb k hk n] at hY ⊢
        rw [hY]; decide
      have h1 := (ruleD j (G k) (BB k (n + 1)) w).trans <|
        (ruleF (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1))) w).trans hU
      obtain ⟨s, hs, hst⟩ := ih (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1))) ::
        ap2 (D k) (ap2 (D j) (G k) (BB k (n + 1))) (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1)))) ::
        (zs ++ ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1))) :: w))
      refine ⟨s ++ (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1))) ::
        ap2 (D k) (ap2 (D j) (G k) (BB k (n + 1))) (ap2 (D k) (G k) (ap2 (D j) (G k) (BB k (n + 1)))) ::
        (zs ++ [ap2 (D k) (BB k (n + 1)) (ap2 (D j) (G k) (BB k (n + 1)))])), ?_, ?_⟩
      · exact hs.append (All34.cons' hP (All34.cons' hQ (hz.append (All34.cons' hc All34.nil'))))
      · simp only [List.append_assoc, List.cons_append]
        exact h1.trans hst

theorem chainSG34 (k : Nat) (hk : 1 ≤ k) (n : Nat) : ∀ (i : Nat) (c : Term) (w : List Term), HnfAut.st c = 34 →
    ∃ c' s, HnfAut.st c' = 34 ∧ All34 s ∧
    HeadSteps (apps (D i) (app S (G k) :: BB k (n + 1) :: c :: w))
      (apps (D 0) (app S (G k) :: BB k (n + 1) :: c' :: (s ++ w))) := by
  intro i
  induction i with
  | zero => intro c w hc; exact ⟨c, [], hc, All34.nil', HeadSteps.refl _⟩
  | succ i ih =>
      intro c w hc
      have hW : HnfAut.st (ap2 (D i) (app S (G k)) (BB k (n + 1))) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_bb k hk n]
        rcases st_Dj i with h | h <;> rw [h] <;> decide
      have hbW : HnfAut.st (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1)))) = 34 := by
        show HnfAut.d (HnfAut.st (BB k (n + 1))) (HnfAut.st (ap2 (D i) (app S (G k)) (BB k (n + 1)))) = 34
        rw [hW, st_bb k hk n]; decide
      have hd : HnfAut.st (ap2 (D k) (ap2 (D i) (app S (G k)) (BB k (n + 1)))
          (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1))))) = 34 := by
        show HnfAut.d (HnfAut.d (HnfAut.st (D k)) (HnfAut.st (ap2 (D i) (app S (G k)) (BB k (n + 1)))))
          (HnfAut.st (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1))))) = 34
        rw [hW, hbW, st_D k hk]; decide
      obtain ⟨c', s, hc', hs, hst⟩ := ih (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1))))
        (ap2 (D k) (ap2 (D i) (app S (G k)) (BB k (n + 1))) (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1)))) :: c :: w) hbW
      refine ⟨c', s ++ [ap2 (D k) (ap2 (D i) (app S (G k)) (BB k (n + 1)))
        (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1)))), c], hc', ?_, ?_⟩
      · exact hs.append (All34.cons' hd (All34.cons' hc All34.nil'))
      · simp only [List.append_assoc, List.cons_append]
        exact (ruleD i (app S (G k)) (BB k (n + 1)) (c :: w)).trans <|
          (rootS (G k) (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1))) (c :: w)).trans <|
          (ruleF (D k) (ap2 (D i) (app S (G k)) (BB k (n + 1)))
            (app (BB k (n + 1)) (ap2 (D i) (app S (G k)) (BB k (n + 1)))) (c :: w)).trans hst

def bk (k n : Nat) : Term := BB k (n + 1)
def Mk (k n : Nat) : Term := ap2 (G k) (app S (G k)) (bk k n)
def Zk (k n : Nat) : Term := ap2 (D k) (app S (G k)) (bk k n)
def Mp (k n : Nat) : Term := ap2 (app S (G k)) (app S (app S (G k))) (bk k n)
def Vk (k n : Nat) : Term := app (Mp k n) (app (bk k n) (Mp k n))
def Pb (k n : Nat) : Term := ap2 (D k) (G k) (bk k n)
def Qb (k n : Nat) : Term := ap2 (D k) (bk k n) (Pb k n)
def c1 (k n : Nat) : Term := ap2 (D k) (BB k n) (bk k n)

/-- **Period lemma with states**: for k ≥ 1, G B_n B_{n+1} r⃗ ⟶h* G B_{n+1} B_{n+2} (s⃗ ++ r⃗) with every entry of s⃗ in
BEKW state 34 (so no entry has an hnf, `HnfAut.noHnf_of_st`). -/
theorem period34 (k : Nat) (hk : 1 ≤ k) (n : Nat) (r : List Term) : ∃ s : List Term, All34 s ∧ s ≠ [] ∧
    HeadSteps (apps (G k) (BB k n :: BB k (n + 1) :: r)) (apps (G k) (BB k (n + 1) :: BB k (n + 2) :: (s ++ r))) := by
  have hb : HnfAut.st (bk k n) = 23 := st_bb k hk n
  have hG := st_Gk k hk
  have hDk := st_D k hk
  have hc1 : HnfAut.st (c1 k n) = 34 := by
    simp only [c1, ap2, HnfAut.st, hDk, hb]
    rcases st_BB k hk n with h | h <;> rw [h] <;> decide
  obtain ⟨z1, hz1, hP1, hQ1, h1⟩ := unfoldUH34 k hk n (bk k n) (c1 k n) r (Or.inl hb)
  obtain ⟨z2, hz2, hP2, hQ2, h2⟩ := unfoldUH34 k hk (n + 1) (Pb k n) (Qb k n) (z1 ++ c1 k n :: r) (Or.inr hP1)
  obtain ⟨s3, hs3, h3⟩ := chainG34 k hk n k (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
      (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))
  have hM : HnfAut.st (Mk k n) = 34 := by simp only [Mk, ap2, HnfAut.st, hG, hb]; decide
  have hbM : HnfAut.st (app (bk k n) (Mk k n)) = 34 := by simp only [HnfAut.st, hb, hM]; decide
  have hDM : HnfAut.st (ap2 (D k) (Mk k n) (app (bk k n) (Mk k n))) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hM, hb]; decide
  have hZ : HnfAut.st (Zk k n) = 34 := by simp only [Zk, ap2, HnfAut.st, hG, hb, hDk]; decide
  have hbZ : HnfAut.st (app (bk k n) (Zk k n)) = 34 := by simp only [HnfAut.st, hb, hZ]; decide
  have hDZ : HnfAut.st (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n))) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hZ, hb]; decide
  have h4 : HeadSteps (apps (D 0) (G k :: bk k n :: (s3 ++ (ap2 (D k) (G k) (Pb k n) ::
        ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) :: (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))))
      (apps (D k) (app S (G k) :: bk k n :: app (bk k n) (Zk k n) :: ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
        app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))) := by
    have e := (ruleD0 (G k) (bk k n) (s3 ++ (ap2 (D k) (G k) (Pb k n) ::
        ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) :: (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))).trans <|
      (ruleF (D k) (Mk k n) (app (bk k n) (Mk k n)) (s3 ++ (ap2 (D k) (G k) (Pb k n) ::
        ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) :: (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))).trans <|
      (ruleF (D k) (app S (G k)) (bk k n) (app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))).trans <|
      (rootS (G k) (bk k n) (Zk k n) (app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))).trans <|
      (ruleF (D k) (Zk k n) (app (bk k n) (Zk k n)) (app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))))
    exact e
  obtain ⟨c5, s5, hc5, hs5, h5⟩ := chainSG34 k hk n k (app (bk k n) (Zk k n))
    (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) :: app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
      (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
        (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))) hbZ
  have hMp : HnfAut.st (Mp k n) = 34 := by simp only [Mp, ap2, HnfAut.st, hG, hb]; decide
  have hV : HnfAut.st (Vk k n) = 34 := by simp only [Vk, HnfAut.st, hMp, hb]; decide
  have hDV : HnfAut.st (ap2 (D k) (app (bk k n) (Mp k n)) (Vk k n)) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hb, hMp, hV]; decide
  obtain ⟨z6, hz6, hP6, hQ6, h6⟩ := unfoldUH34 k hk (n + 1) (Mp k n) (Vk k n)
    (ap2 (D k) (app (bk k n) (Mp k n)) (Vk k n) :: c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
      app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
      (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
        (z2 ++ Qb k n :: (z1 ++ c1 k n :: r))))))) (Or.inr hMp)
  refine ⟨ap2 (D k) (G k) (Mp k n) :: ap2 (D k) (Mp k n) (ap2 (D k) (G k) (Mp k n)) ::
    (z6 ++ Vk k n :: ap2 (D k) (app (bk k n) (Mp k n)) (Vk k n) :: c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
      app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
      (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
        (z2 ++ Qb k n :: (z1 ++ [c1 k n]))))))), ?_, List.cons_ne_nil _ _, ?_⟩
  · exact All34.cons' hP6 (All34.cons' hQ6 (hz6.append (All34.cons' hV (All34.cons' hDV (All34.cons' hc5
      (hs5.append (All34.cons' hDZ (All34.cons' hbM (All34.cons' hDM (hs3.append (All34.cons' hP2 (All34.cons' hQ2
        (hz2.append (All34.cons' hQ1 (hz1.append (All34.cons' hc1 All34.nil'))))))))))))))))
  · simp only [List.append_assoc, List.cons_append]
    exact (ruleF (D k) (BB k n) (bk k n) r).trans <| h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <|
      (ruleD0 (app S (G k)) (bk k n) (c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
        app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))))).trans <|
      (rootS (G k) (Mp k n) (app (bk k n) (Mp k n)) (c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
        app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))))).trans <|
      (ruleF (D k) (app (bk k n) (Mp k n)) (Vk k n) (c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
        app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))))).trans <|
      h6.trans (rootS (G k) (app S (app S (G k))) (bk k n) (ap2 (D k) (G k) (Mp k n) ::
        ap2 (D k) (Mp k n) (ap2 (D k) (G k) (Mp k n)) ::
        (z6 ++ Vk k n :: ap2 (D k) (app (bk k n) (Mp k n)) (Vk k n) :: c5 :: (s5 ++ (ap2 (D k) (Zk k n) (app (bk k n) (Zk k n)) ::
        app (bk k n) (Mk k n) :: ap2 (D k) (Mk k n) (app (bk k n) (Mk k n)) ::
        (s3 ++ (ap2 (D k) (G k) (Pb k n) :: ap2 (D k) (Pb k n) (ap2 (D k) (G k) (Pb k n)) ::
          (z2 ++ Qb k n :: (z1 ++ c1 k n :: r)))))))))

-- ## The root's prefix with states: t_k ⟶h* G B₀ B₁ r⃗₀ with every entry of r⃗₀ in state 34

theorem st_Hk (k : Nat) (hk : 1 ≤ k) : HnfAut.st (Hh k) = 24 := by
  simp only [Hh, HnfAut.st, st_Gk k hk]; decide

theorem phaseA34 (k : Nat) (hk : 1 ≤ k) : ∀ i (r : List Term), ∃ s, All34 s ∧
    HeadSteps (apps (D i) (G k :: Hh k :: r)) (apps (D 0) (G k :: Hh k :: (s ++ r))) := by
  intro i
  induction i with
  | zero => intro r; exact ⟨[], All34.nil', HeadSteps.refl _⟩
  | succ i ih =>
      intro r
      have hX : HnfAut.st (ap2 (D i) (G k) (Hh k)) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_Hk k hk]
        rcases st_Dj i with h | h <;> rw [h] <;> decide
      have hP : HnfAut.st (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k))) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_D k hk] at hX ⊢; (try rw [hX]); decide
      have hQ : HnfAut.st (ap2 (D k) (ap2 (D i) (G k) (Hh k)) (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k)))) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_D k hk] at hX hP ⊢; (try rw [hX]); (try rw [hP]); decide
      have hR : HnfAut.st (ap2 (D k) (Hh k) (ap2 (D i) (G k) (Hh k))) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_D k hk, st_Hk k hk] at hX ⊢; (try rw [hX]); decide
      obtain ⟨s, hs, h'⟩ := ih (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k)) ::
        ap2 (D k) (ap2 (D i) (G k) (Hh k)) (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k))) ::
        ap2 (D k) (Hh k) (ap2 (D i) (G k) (Hh k)) :: r)
      refine ⟨s ++ [ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k)),
        ap2 (D k) (ap2 (D i) (G k) (Hh k)) (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k))),
        ap2 (D k) (Hh k) (ap2 (D i) (G k) (Hh k))], hs.append (All34.cons' hP (All34.cons' hQ (All34.cons' hR All34.nil'))), ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact (ruleD i (G k) (Hh k) r).trans <| (ruleF (D k) (Hh k) (ap2 (D i) (G k) (Hh k)) r).trans <|
        (ruleF (D k) (G k) (ap2 (D i) (G k) (Hh k)) (ap2 (D k) (Hh k) (ap2 (D i) (G k) (Hh k)) :: r)).trans <|
        (ruleF (D k) (ap2 (D i) (G k) (Hh k)) (ap2 (D k) (G k) (ap2 (D i) (G k) (Hh k)))
          (ap2 (D k) (Hh k) (ap2 (D i) (G k) (Hh k)) :: r)).trans h'

theorem phaseB34 (k : Nat) (hk : 1 ≤ k) : ∀ i (c : Term) (r : List Term), HnfAut.st c = 34 → ∃ c' s,
    HnfAut.st c' = 34 ∧ All34 s ∧
    HeadSteps (apps (D i) (app S (G k) :: Hh k :: c :: r)) (apps (D 0) (app S (G k) :: Hh k :: c' :: (s ++ r))) := by
  intro i
  induction i with
  | zero => intro c r hc; exact ⟨c, [], hc, All34.nil', HeadSteps.refl _⟩
  | succ i ih =>
      intro c r hc
      have hW : HnfAut.st (ap2 (D i) (app S (G k)) (Hh k)) = 34 := by
        simp only [ap2, HnfAut.st, st_Gk k hk, st_Hk k hk]
        rcases st_Dj i with h | h <;> rw [h] <;> decide
      have hHW : HnfAut.st (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k))) = 34 := by
        show HnfAut.d (HnfAut.st (Hh k)) (HnfAut.st (ap2 (D i) (app S (G k)) (Hh k))) = 34
        rw [st_Hk k hk, hW]; decide
      have hd : HnfAut.st (ap2 (D k) (ap2 (D i) (app S (G k)) (Hh k)) (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k)))) = 34 := by
        show HnfAut.d (HnfAut.d (HnfAut.st (D k)) (HnfAut.st (ap2 (D i) (app S (G k)) (Hh k))))
          (HnfAut.st (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k)))) = 34
        rw [st_D k hk, hW, hHW]; decide
      obtain ⟨c', s, hc', hs, h'⟩ := ih (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k)))
        (ap2 (D k) (ap2 (D i) (app S (G k)) (Hh k)) (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k))) :: c :: r) hHW
      refine ⟨c', s ++ [ap2 (D k) (ap2 (D i) (app S (G k)) (Hh k)) (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k))), c], hc',
        hs.append (All34.cons' hd (All34.cons' hc All34.nil')), ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact (ruleD i (app S (G k)) (Hh k) (c :: r)).trans <|
        (rootS (G k) (Hh k) (ap2 (D i) (app S (G k)) (Hh k)) (c :: r)).trans <|
        (ruleF (D k) (ap2 (D i) (app S (G k)) (Hh k)) (app (Hh k) (ap2 (D i) (app S (G k)) (Hh k))) (c :: r)).trans h'

def M0k (k : Nat) : Term := ap2 (G k) (app S (G k)) (Hh k)
def Z0k (k : Nat) : Term := ap2 (D k) (app S (G k)) (Hh k)
def M0p (k : Nat) : Term := ap2 (app S (G k)) (app S (app S (G k))) (Hh k)
def V0k (k : Nat) : Term := app (M0p k) (app (Hh k) (M0p k))

/-- **The root's prefix with states**: t_k ⟶h* G B₀ B₁ r⃗₀ with every entry of r⃗₀ in state 34 (k ≥ 1). -/
theorem root34 (k : Nat) (hk : 1 ≤ k) : ∃ r : List Term, All34 r ∧ HeadSteps (tk k) (apps (G k) (BB k 0 :: BB k 1 :: r)) := by
  have hG := st_Gk k hk
  have hH := st_Hk k hk
  have hDk := st_D k hk
  have hT : HeadSteps (tk k) (apps (D k) [G k, Hh k]) :=
    (rootS (app (ap2 S S S) S) (app S S) (D k) []).trans <| (rootS S S S (D k :: G k :: [])).trans <|
      (rootS S (app S S) (D k) (G k :: [])).trans (rootS (D k) (G k) (G k) [])
  obtain ⟨s1, hs1, hA⟩ := phaseA34 k hk k []
  have hM0 : HnfAut.st (M0k k) = 34 := by simp only [M0k, ap2, HnfAut.st, hG, hH]; decide
  have hHM0 : HnfAut.st (app (Hh k) (M0k k)) = 34 := by simp only [HnfAut.st, hH, hM0]; decide
  have hDM0 : HnfAut.st (ap2 (D k) (M0k k) (app (Hh k) (M0k k))) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hM0, hH]; decide
  have hZ : HnfAut.st (Z0k k) = 34 := by simp only [Z0k, ap2, HnfAut.st, hG, hH, hDk]; decide
  have hHZ : HnfAut.st (app (Hh k) (Z0k k)) = 34 := by simp only [HnfAut.st, hH, hZ]; decide
  have hDZ : HnfAut.st (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k))) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hZ, hH]; decide
  have hM : HeadSteps (apps (D 0) (G k :: Hh k :: (s1 ++ [])))
      (apps (D k) (app S (G k) :: Hh k :: app (Hh k) (Z0k k) :: ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
        app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))) :=
    (ruleD0 (G k) (Hh k) (s1 ++ [])).trans <| (ruleF (D k) (M0k k) (app (Hh k) (M0k k)) (s1 ++ [])).trans <|
      (ruleF (D k) (app S (G k)) (Hh k) (app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))).trans <|
      (rootS (G k) (Hh k) (Z0k k) (app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))).trans <|
      (ruleF (D k) (Z0k k) (app (Hh k) (Z0k k)) (app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ [])))
  obtain ⟨c', s3, hc', hs3, hB⟩ := phaseB34 k hk k (app (Hh k) (Z0k k))
    (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) :: app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ [])) hHZ
  have hMp : HnfAut.st (M0p k) = 34 := by simp only [M0p, ap2, HnfAut.st, hG, hH]; decide
  have hV : HnfAut.st (V0k k) = 34 := by simp only [V0k, HnfAut.st, hMp, hH]; decide
  have hDV : HnfAut.st (ap2 (D k) (app (Hh k) (M0p k)) (V0k k)) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hH, hMp, hV]; decide
  have hP : HnfAut.st (ap2 (D k) (G k) (M0p k)) = 34 := by simp only [ap2, HnfAut.st, hDk, hG, hMp]; decide
  have hQ : HnfAut.st (ap2 (D k) (M0p k) (ap2 (D k) (G k) (M0p k))) = 34 := by
    simp only [ap2, HnfAut.st, hDk, hG, hMp]; decide
  refine ⟨ap2 (D k) (G k) (M0p k) :: ap2 (D k) (M0p k) (ap2 (D k) (G k) (M0p k)) :: V0k k ::
      ap2 (D k) (app (Hh k) (M0p k)) (V0k k) :: c' :: (s3 ++ (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
      app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))), ?_, ?_⟩
  · exact All34.cons' hP (All34.cons' hQ (All34.cons' hV (All34.cons' hDV (All34.cons' hc' (hs3.append
      (All34.cons' hDZ (All34.cons' hHM0 (All34.cons' hDM0 (hs1.append All34.nil')))))))))
  · exact hT.trans <| hA.trans <| hM.trans <| hB.trans <|
      (ruleD0 (app S (G k)) (Hh k) (c' :: (s3 ++ (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
        app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))))).trans <|
      (rootS (G k) (M0p k) (app (Hh k) (M0p k)) (c' :: (s3 ++ (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
        app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))))).trans <|
      (ruleF (D k) (app (Hh k) (M0p k)) (V0k k) (c' :: (s3 ++ (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
        app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))))).trans <|
      (ruleF (D k) (G k) (M0p k) (V0k k :: ap2 (D k) (app (Hh k) (M0p k)) (V0k k) :: c' :: (s3 ++
        (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) :: app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))))).trans <|
      (ruleF (D k) (M0p k) (ap2 (D k) (G k) (M0p k)) (V0k k :: ap2 (D k) (app (Hh k) (M0p k)) (V0k k) :: c' :: (s3 ++
        (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) :: app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ []))))).trans <|
      (rootS (G k) (app S (app S (G k))) (Hh k) (ap2 (D k) (G k) (M0p k) :: ap2 (D k) (M0p k) (ap2 (D k) (G k) (M0p k)) ::
        V0k k :: ap2 (D k) (app (Hh k) (M0p k)) (V0k k) :: c' :: (s3 ++ (ap2 (D k) (Z0k k) (app (Hh k) (Z0k k)) ::
        app (Hh k) (M0k k) :: ap2 (D k) (M0k k) (app (Hh k) (M0k k)) :: (s1 ++ [])))))

-- ## Theorem L, the glue: every late enough head reduct of t_k has, at any fixed bottom position, an entry of state 34

theorem hstep_sz_le {t u : Term} (h : HeadStep t u) : leafCount t ≤ leafCount u := by
  induction h with
  | root f g x => have := leafCount_pos x; simp only [leafCount]; omega
  | arg a _ ih => simp only [leafCount]; omega

theorem hsteps_sz_le {t u : Term} (h : HeadSteps t u) : leafCount t ≤ leafCount u := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans (hstep_sz_le s) ih

theorem sz_apps : ∀ (l : List Term) (h : Term), l.length ≤ leafCount (apps h l)
  | [], h => Nat.zero_le _
  | a :: l, h => by
      have h1 := sz_apps l (app h a)
      have h2 : leafCount (apps (app h a) l) ≥ l.length + 1 := by
        have : ∀ (l : List Term) (g : Term), leafCount g + l.length ≤ leafCount (apps g l) := by
          intro l
          induction l with
          | nil => intro g; simp [apps]
          | cons b l ih => intro g; have := ih (app g b); have := leafCount_pos b; simp only [apps, leafCount, List.length_cons] at *; omega
        have := this l (app h a); have := leafCount_pos (app h a); omega
      simpa using h2

/-- the configurations C_n on the head path of t_k, with their frozen part `S` (all in state 34, length ≥ n). -/
theorem configs (k : Nat) (hk : 1 ≤ k) : ∀ n, ∃ S : List Term, All34 S ∧ n ≤ S.length ∧
    HeadSteps (tk k) (apps (G k) (BB k n :: BB k (n + 1) :: S)) := by
  intro n
  induction n with
  | zero => obtain ⟨r, hr, h⟩ := root34 k hk; exact ⟨r, hr, Nat.zero_le _, h⟩
  | succ n ih =>
      obtain ⟨S, hS, hl, h⟩ := ih
      obtain ⟨s, hs, hne, hp⟩ := period34 k hk n S
      refine ⟨s ++ S, hs.append hS, ?_, h.trans hp⟩
      have : 1 ≤ s.length := by cases s with | nil => exact absurd rfl hne | cons _ _ => simp
      simp only [List.length_append]; omega

/-- the bottom-`p` argument of `w` (p = 0: the last argument). -/
def bot (w : Term) (p : Nat) : Option Term := ((unapps w).2.reverse)[p]?

/-- **Glue of Theorem L** (R86 review, the reviewer's choice-free version). For every head reduct w of t_k and every position p,
some later head reduct w′ has at bottom position p a term of BEKW state 34. So a permanent item of t_k (constant at a
fixed bottom position from some reduct on) has state 34, hence no hnf (`HnfAut.noHnf_of_st`): adepth(t_k) ≥ 2 [paper glue]. -/
theorem lowerL (k : Nat) (hk : 1 ≤ k) (w : Term) (hw : HeadSteps (tk k) w) (p : Nat) :
    ∃ w', HeadSteps w w' ∧ ∃ c, bot w' p = some c ∧ HnfAut.st c = 34 := by
  obtain ⟨S, hS, hl, hC⟩ := configs k hk (leafCount w + p + 1)
  have hsz := sz_apps (BB k (leafCount w + p + 1) :: BB k (leafCount w + p + 1 + 1) :: S) (G k)
  rcases hC.comparable hw with h | h
  · exfalso
    have h1 := hsteps_sz_le h
    simp only [List.length_cons] at hsz
    have h2 : leafCount w + p + 1 ≤ leafCount w := Nat.le_trans hl (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)) (Nat.le_trans hsz h1))
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) h2)
  · refine ⟨_, h, ?_⟩
    have hp : p < S.length := by omega
    have hu : (unapps (apps (G k) (BB k (leafCount w + p + 1) :: BB k (leafCount w + p + 1 + 1) :: S))).2.reverse
        = S.reverse ++ ([BB k (leafCount w + p + 1) :: BB k (leafCount w + p + 1 + 1) :: []].flatten).reverse ++ ((unapps (G k)).2).reverse := by
      rw [unapps_apps]; simp
    refine ⟨S.reverse[p]'(by simpa using hp), ?_, hS _ (List.mem_reverse.mp (List.getElem_mem _))⟩
    unfold bot
    rw [hu, List.append_assoc, List.getElem?_append_left (by simpa using hp)]
    exact List.getElem?_eq_getElem _

-- ## Theorem L in certificate form (Stage 559): t_k has no certificate of length ≤ 1

theorem bot_apps (E c : Term) (r : List Term) : bot (apps (app E c) r) r.length = some c := by
  unfold bot
  rw [unapps_apps]
  show ((unapps E).2 ++ [c] ++ r).reverse[r.length]? = some c
  rw [List.reverse_append, List.getElem?_append_right (by simp)]
  simp

theorem kfree_of_apps : ∀ {h : Term} (l : List Term), KFree (apps h l) → KFree h
  | _, [], hk => hk
  | h, a :: l, hk => by
      have h1 := kfree_of_apps (h := app h a) l hk
      cases h1 with
      | app h2 _ => exact h2

theorem kfree_tk (k : Nat) : KFree (tk k) :=
  .app (.app (.app .S (.app (.app (.app .S .S) .S) .S)) (.app .S .S)) (kfree_D k)

/-- every certified item of t_k is in BEKW state 34 (`certItem_perm` + `lowerL` at the item's bottom position). -/
theorem certItem_st (k : Nat) (hk : 1 ≤ k) {c : Term} (hc : CertItem (tk k) c) : HnfAut.st c = 34 := by
  obtain ⟨E, r, ht, hperm⟩ := certItem_perm hc
  obtain ⟨w', hw', c', hb, hs⟩ := lowerL k hk _ ht r.length
  obtain ⟨E', rfl, _⟩ := hperm w' hw'
  rw [bot_apps] at hb
  obtain rfl : c = c' := Option.some.inj hb
  exact hs

/-- every certified item of t_k is K-free and has no hnf. -/
theorem certItem_noHnf (k : Nat) (hk : 1 ≤ k) {c : Term} (hc : CertItem (tk k) c) : NoHnf c := by
  obtain ⟨E, r, ht, hE⟩ := hc
  have h1 := kfree_of_apps r ((kfree_tk k).of_steps ht.steps)
  cases h1 with
  | app _ h2 => exact HnfAut.noHnf_of_st h2 (certItem_st k hk ⟨E, r, ht, hE⟩)

theorem noHnf_tk (k : Nat) (hk : 1 ≤ k) : NoHnf (tk k) := by
  refine HnfAut.noHnf_of_st (kfree_tk k) ?_
  simp only [tk, ap2, HnfAut.st, st_D k hk]
  decide

/-- **Theorem L in certificate form** [kernel]: for k ≥ 1, t_k has no certificate of length 0 or 1 (with
`theoremU`: the certified depth of t_k lies in [2, k + 2]). -/
theorem theoremL (k : Nat) (hk : 1 ≤ k) : ∀ d, d ≤ 1 → ¬ DepthLE (tk k) d := by
  intro d hd h
  cases h with
  | hnf hw hs => exact absurd (Nat.le_trans (noHnf_tk k hk _ hw.steps) hs) (by decide)
  | @item _ c n hc hd' =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hd)
      subst hn0
      cases hd' with
      | hnf hw hs => exact absurd (Nat.le_trans (certItem_noHnf k hk hc _ hw.steps) hs) (by decide)

end DepthTower
