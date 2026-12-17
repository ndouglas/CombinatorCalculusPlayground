--! # Stage 426: the descent, relative to an hnf oracle
-- RTA #97, the C30 line (`docs/rta97-notes.md` §5). Theorems B and C (Stages 417–424) are stated
-- for a permanent stream `IsStream G b c` given as data. The descent of notes §5 says every
-- K-free head-divergent term has one: from the engine `G b` make root steps — whenever the
-- operator head-reduces to a two-argument hnf `S p q`, pass to `(p b, q b)` — until the operator
-- is head-divergent, then peel off the bottom as a permanent item and continue inside the
-- operator. This file builds that stream and transfers Theorems B and C to every K-free
-- head-divergent term.
--
-- Axiom discipline. Choosing at each step whether the operator has an hnf is the only classical
-- content, and it is a parameter: an `HnfOracle` decides head normalisation and carries its
-- specification (classically one exists). Nothing below chooses; sequences are built by
-- structural recursion and the least stopping index by a `WellFounded.fix` search (`findLeast`),
-- so every theorem depends on at most `[propext, Quot.sound]`. Two paper-level results enter as
-- explicit hypotheses: top termination (`TopTerm`, Waldmann 1998) and BEKW Theorem 14 (no K-free
-- argument-spiral, `h14`, Waldmann 2000), the latter only for Theorem B.
--
--   * Oracle (Stage 1): `findLeast` — constructive least witness (Mathlib's `Nat.findX`);
--     `HnfOracle`; `RootChainN n` — `RootChain` with its number of root steps, `bottom_lt`;
--     `TopTerm`; `Good`, `Good.hnf_shape`; `rootIter`, `rootIter_good` — the oracle's root-step
--     iteration is a genuine chain of good engines until the oracle stops.
--   * Round (Stage 2): `GoodEng`; `exists_stop` (from `TopTerm`); `stopIdx` (least stop);
--     `descendRound`, `descendRound_round` — one oracle round is a `Round`.
--   * Stream (Stage 3): `descent`, `dG`/`db`/`dc`; `descent_isStream`, `descent_good`;
--     `GoodEng.ofTerm` — a K-free head-divergent term is a good engine.
--   * The three term-level theorems: `exists_stream` (every K-free head-divergent term is the
--     engine `E_0` of a permanent stream of good engines), `items_unbounded_of_noHnf` (Theorem B
--     for terms, modulo `h14`), `item_periodic_of_noHnf` (Theorem C for terms).
import CombinatorCalculusPlayground.Universality.ItemGrowth

open Term

private def lbp (p : Nat → Prop) (m n : Nat) : Prop := m = n + 1 ∧ ∀ k, k ≤ n → ¬ p k

private theorem wf_lbp {p : Nat → Prop} (h : ∃ n, p n) : WellFounded (lbp p) := by
  obtain ⟨n, pn⟩ := h
  refine ⟨fun k => ?_⟩
  have key : ∀ m k, n ≤ k + m → Acc (lbp p) k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      refine Acc.intro k (fun y ⟨_, hy⟩ => absurd pn (hy n (by omega)))
    | succ m ih =>
      intro k hk
      refine Acc.intro k (fun y ⟨hyk, _⟩ => ih y (by omega))
  exact key n k (by omega)

/-- Constructive least witness: from `∃ n, p n` with `p` decidable, the least such `n`, as data.
Standard `WellFounded.fix` construction (Mathlib's `Nat.findX`, ported); no choice. -/
def findLeast {p : Nat → Prop} [DecidablePred p] (h : ∃ n, p n) :
    {n // p n ∧ ∀ m, m < n → ¬ p m} :=
  (wf_lbp h).fix
    (C := fun k => (∀ n, n < k → ¬ p n) → {n // p n ∧ ∀ m, m < n → ¬ p m})
    (fun m IH al =>
      if pm : p m then ⟨m, pm, al⟩
      else
        have : ∀ n, n ≤ m → ¬ p n := fun n hn =>
          (Nat.lt_or_eq_of_le hn).elim (al n) fun e => e ▸ pm
        IH (m + 1) ⟨rfl, this⟩ fun n hn => this n (Nat.le_of_lt_succ hn))
    0 (fun _ h => absurd h (Nat.not_lt_zero _))

theorem findLeast_spec {p : Nat → Prop} [DecidablePred p] (h : ∃ n, p n) :
    p (findLeast h).1 ∧ ∀ m, m < (findLeast h).1 → ¬ p m :=
  (findLeast h).2

/-- An hnf oracle: decides head normalisation of **K-free** terms and comes with its specification. Classically
one exists (`probes/lean_checks/OracleNonempty.lean`, a meta-level check using choice, outside the library); nothing below chooses. Stage 550 fix: until then the specification ranged over all terms, and since head
steps fire only the S rule, `K S S S` had no valid answer — the type was empty (`HnfOracleAll.empty`) and every
oracle-relative theorem was vacuous. -/
structure HnfOracle where
  hnf : Term → Option Term
  some_spec : ∀ {t h : Term}, KFree t → hnf t = some h → HeadSteps t h ∧ spineLength h ≤ 2
  none_spec : ∀ {t : Term}, KFree t → hnf t = none → NoHnf t

/-! ### Regression control (Stage 550 review B1): the pre-fix oracle type is empty

`HnfOracleAll` is `HnfOracle` as stated from Stage 426 to Stage 550, its specification over **all** terms. `K S S S`
has spine length 3 and no head step (head steps fire only the S rule), yet one K step gives `S S`: no answer is
valid, so the type is uninhabited (`HnfOracleAll.empty`, axioms [propext]) and every theorem taking it as a
hypothesis was vacuous. Kept only to document the defect; nothing uses it. -/

/-- The pre-Stage-550 oracle specification (over all terms, K included). Uninhabitable: `HnfOracleAll.empty`. -/
structure HnfOracleAll where
  hnf : Term → Option Term
  some_spec : ∀ {t h : Term}, hnf t = some h → HeadSteps t h ∧ spineLength h ≤ 2
  none_spec : ∀ {t : Term}, hnf t = none → NoHnf t

/-- `K S S S`. -/
def kSSS : Term := app (app (app K S) S) S

theorem kSSS_not_noHnf : ¬ NoHnf kSSS := fun h => by
  have := h _ (Steps.tail (Step.appL (Step.K_red S S)) (Steps.refl _))
  simp [spineLength] at this

theorem kSSS_no_headStep {u : Term} (h : HeadStep kSSS u) : False := by
  unfold kSSS at h
  cases h with
  | arg _ h1 => cases h1 with
    | arg _ h2 => cases h2 with
      | arg _ h3 => cases h3

theorem kSSS_headSteps {w : Term} (h : HeadSteps kSSS w) : w = kSSS := by
  cases h with
  | refl => rfl
  | tail s _ => exact (kSSS_no_headStep s).elim

/-- **The pre-fix oracle type is empty** [kernel, regression control]: `K S S S` admits neither answer. -/
theorem HnfOracleAll.empty (O : HnfOracleAll) : False := by
  cases hO : O.hnf kSSS with
  | none => exact kSSS_not_noHnf (O.none_spec hO)
  | some w =>
    obtain ⟨hs, hsp⟩ := O.some_spec hO
    rw [kSSS_headSteps hs] at hsp
    simp [kSSS, spineLength] at hsp

/-- `n` root steps from the engine `G b`, each after the operator head-reduces to a two-argument hnf. -/
inductive RootChainN : Nat → Term → Term → Term → Term → Prop
  | refl (G b : Term) : RootChainN 0 G b G b
  | step {n : Nat} {G b p q G' b' : Term} : HeadSteps G (app (app S p) q) →
      RootChainN n (app p b) (app q b) G' b' → RootChainN (n + 1) G b G' b'

theorem RootChainN.rootChain {n : Nat} {G b G' b' : Term} (h : RootChainN n G b G' b') :
    RootChain G b G' b' := by
  induction h with
  | refl G b => exact RootChain.refl G b
  | step hs _ ih => exact RootChain.step hs ih

/-- After at least one root step the bottom has strictly grown. -/
theorem RootChainN.bottom_lt {n : Nat} {G b G' b' : Term} (h : RootChainN (n + 1) G b G' b') :
    leafCount b < leafCount b' := by
  cases h with
  | @step _ _ _ p q _ _ _ hc =>
    have := hc.rootChain.subterm.leafCount_le
    have := leafCount_pos q
    simp only [leafCount] at *
    omega

/-- Top termination (Waldmann 1998, paper-level; a hypothesis here): from a K-free head-divergent engine the
root steps stop — after some `n` of them every operator reached is head-divergent. -/
def TopTerm : Prop := ∀ G b : Term, KFree (app G b) → NoHnf (app G b) →
  ∃ n, ∀ G' b', RootChainN n G b G' b' → NoHnf G'

/-- A good engine: K-free and head-divergent. -/
def Good (G b : Term) : Prop := KFree (app G b) ∧ NoHnf (app G b)

/-- The hnf the oracle returns for the operator of a good engine is a two-argument `S`-hnf, and the root step
through it keeps the engine good. -/
theorem Good.hnf_shape (O : HnfOracle) {G b h : Term} (hg : Good G b) (hh : O.hnf G = some h) :
    ∃ p q, h = app (app S p) q ∧ HeadSteps G (app (app S p) q) ∧ Good (app p b) (app q b) := by
  have hkG : KFree G := by cases hg.1 with | app hl _ => exact hl
  obtain ⟨hs, hsp⟩ := O.some_spec hkG hh
  have hsb : app G b ⟶* app h b := (hs.congArg b).steps
  have h3 := hg.2 _ hsb
  have hkh : KFree h := hkG.of_steps hs.steps
  simp only [spineLength] at h3
  have h2 : spineLength h = 2 := by omega
  match h, h2, hkh, hs, hsb with
  | app (app x p) q, h2, hkh, hs, hsb =>
    simp only [spineLength] at h2
    have hx : spineLength x = 0 := by omega
    match x, hx, hkh with
    | Term.K, _, hkh =>
      cases hkh with | app hl _ => cases hl with | app hK _ => cases hK
    | Term.S, _, _ =>
      refine ⟨p, q, rfl, hs, ?_⟩
      have hst : app G b ⟶* app (app p b) (app q b) :=
        Steps.trans hsb (Steps.tail (Step.S_red p q b) (Steps.refl _))
      exact ⟨hg.1.of_steps hst, hg.2.of_steps hst⟩

/-- The oracle's root-step iteration from `G b`: stays put once the oracle says the operator is head-divergent
(or returns anything but an `S p q`). -/
def rootIter (O : HnfOracle) (G b : Term) : Nat → Term × Term
  | 0 => (G, b)
  | n + 1 =>
    match rootIter O G b n with
    | (G', b') =>
      match O.hnf G' with
      | some (app (app S p) q) => (app p b', app q b')
      | _ => (G', b')

/-- Extend a root chain by one root step at its end. -/
theorem RootChainN.snoc {n : Nat} {G b G' b' p q : Term} (h : RootChainN n G b G' b')
    (hs : HeadSteps G' (app (app S p) q)) : RootChainN (n + 1) G b (app p b') (app q b') := by
  induction h with
  | refl G b => exact RootChainN.step hs (RootChainN.refl _ _)
  | step hs' _ ih => exact RootChainN.step hs' (ih hs)

/-- One unfolding of `rootIter` when the oracle returns `S p q`. -/
theorem rootIter_succ_of (O : HnfOracle) {G b p q : Term} {n : Nat}
    (h : O.hnf (rootIter O G b n).1 = some (app (app S p) q)) :
    rootIter O G b (n + 1) = (app p (rootIter O G b n).2, app q (rootIter O G b n).2) := by
  simp only [rootIter]
  revert h
  cases rootIter O G b n with
  | mk G' b' => intro h; simp only at h ⊢; rw [h]

/-- As long as the oracle has not stopped, the iteration is a genuine root chain between good engines. -/
theorem rootIter_good (O : HnfOracle) {G b : Term} (hg : Good G b) :
    ∀ n, (∀ i, i < n → O.hnf (rootIter O G b i).1 ≠ none) →
      Good (rootIter O G b n).1 (rootIter O G b n).2 ∧
      RootChainN n G b (rootIter O G b n).1 (rootIter O G b n).2 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hg, RootChainN.refl G b⟩
  | succ n ih =>
    intro hne
    obtain ⟨hgn, hcn⟩ := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    have hn := hne n (Nat.lt_succ_self n)
    cases ho : O.hnf (rootIter O G b n).1 with
    | none => exact absurd ho hn
    | some h =>
      obtain ⟨p, q, rfl, hs, hgood⟩ := Good.hnf_shape O hgn ho
      rw [rootIter_succ_of O ho]
      exact ⟨hgood, hcn.snoc hs⟩

-- ## Stage 2: one round
--
-- From a good engine the oracle's iteration stops (top termination), and at the least stopping
-- index `i` the operator `G'` is head-divergent, so it splits as `G'' b''`: the new good engine,
-- with the bottom `c` reached as the permanent item. Zero root steps is `Round.zero`, at least one
-- is `Round.pos` (the bottom strictly grew, so the round is nontrivial).

/-- A good engine as data: operator, bottom, and the proof that `G b` is K-free and head-divergent. -/
structure GoodEng where
  G : Term
  b : Term
  good : Good G b

/-- Under top termination the oracle's iteration from a good engine stops. -/
theorem exists_stop (O : HnfOracle) (htop : TopTerm) (e : GoodEng) :
    ∃ i, O.hnf (rootIter O e.G e.b i).1 = none := by
  obtain ⟨n, hn⟩ := htop e.G e.b e.good.1 e.good.2
  have aux : ∀ m, (∃ i, i < m ∧ O.hnf (rootIter O e.G e.b i).1 = none) ∨
      (∀ i, i < m → O.hnf (rootIter O e.G e.b i).1 ≠ none) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun i hi => absurd hi (Nat.not_lt_zero _))
    | succ m ih =>
      rcases ih with ⟨i, hi, h⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · cases hm : O.hnf (rootIter O e.G e.b m).1 with
        | none => exact Or.inl ⟨m, Nat.lt_succ_self m, hm⟩
        | some h =>
          refine Or.inr (fun i hi => ?_)
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
          · exact hall i hi'
          · rw [hm]; intro hc; cases hc
  rcases aux n with ⟨i, _, h⟩ | hall
  · exact ⟨i, h⟩
  · refine ⟨n, ?_⟩
    have hnh := hn _ _ (rootIter_good O e.good n hall).2
    have hkn : KFree (rootIter O e.G e.b n).1 := by
      cases (rootIter_good O e.good n hall).1.1 with | app hl _ => exact hl
    cases ho : O.hnf (rootIter O e.G e.b n).1 with
    | none => rfl
    | some h =>
      obtain ⟨hs, hsp⟩ := O.some_spec hkn ho
      have := hnh _ hs.steps
      omega

/-- Split an application into operator and argument (atoms get themselves twice). -/
def split : Term → Term × Term
  | app l r => (l, r)
  | t => (t, t)

theorem split_eq {t : Term} (h : 3 ≤ spineLength t) : t = app (split t).1 (split t).2 := by
  cases t with
  | app l r => rfl
  | _ => simp only [spineLength] at h; omega

/-- The index at which the oracle round from `e` stops: the least `i` with `O.hnf (rootIter O e.G e.b i).1 = none`. -/
def stopIdx (O : HnfOracle) (htop : TopTerm) (e : GoodEng) : Nat := (findLeast (exists_stop O htop e)).1

private theorem stopIdx_spec (O : HnfOracle) (htop : TopTerm) (e : GoodEng) :
    O.hnf (rootIter O e.G e.b (stopIdx O htop e)).1 = none ∧
      ∀ i, i < stopIdx O htop e → O.hnf (rootIter O e.G e.b i).1 ≠ none :=
  findLeast_spec (exists_stop O htop e)

private theorem stop_good (O : HnfOracle) (htop : TopTerm) (e : GoodEng) :
    Good (split (rootIter O e.G e.b (stopIdx O htop e)).1).1
      (split (rootIter O e.G e.b (stopIdx O htop e)).1).2 := by
  obtain ⟨hnone, hbelow⟩ := stopIdx_spec O htop e
  have hg := (rootIter_good O e.good _ hbelow).1
  have hk : KFree (rootIter O e.G e.b (stopIdx O htop e)).1 := by
    cases hg.1 with | app hl _ => exact hl
  have hno := O.none_spec hk hnone
  have heq := split_eq hno.self
  rw [heq] at hk hno
  exact ⟨hk, hno⟩

/-- One oracle round from a good engine: the next good engine and the permanent item made. -/
def descendRound (O : HnfOracle) (htop : TopTerm) (e : GoodEng) : GoodEng × Term :=
  (⟨(split (rootIter O e.G e.b (stopIdx O htop e)).1).1,
    (split (rootIter O e.G e.b (stopIdx O htop e)).1).2, stop_good O htop e⟩,
   (rootIter O e.G e.b (stopIdx O htop e)).2)

/-- The round is a `Round` in the sense of `ItemGrowth.lean`. -/
theorem descendRound_round (O : HnfOracle) (htop : TopTerm) (e : GoodEng) :
    Round e.G e.b (descendRound O htop e).1.G (descendRound O htop e).1.b (descendRound O htop e).2 := by
  obtain ⟨hnone, hbelow⟩ := stopIdx_spec O htop e
  have hchain := (rootIter_good O e.good _ hbelow).2
  have hk : KFree (rootIter O e.G e.b (stopIdx O htop e)).1 := by
    cases (rootIter_good O e.good _ hbelow).1.1 with | app hl _ => exact hl
  have heq := split_eq (O.none_spec hk hnone).self
  simp only [descendRound]
  generalize stopIdx O htop e = i at hchain heq
  cases i with
  | zero =>
    have h0 : rootIter O e.G e.b 0 = (e.G, e.b) := rfl
    rw [h0] at heq ⊢
    simp only at heq ⊢
    have hR := Round.zero (split e.G).1 (split e.G).2 e.b
    rw [← heq] at hR
    exact hR
  | succ k =>
    have hlt := hchain.bottom_lt
    have hc := hchain.rootChain
    rw [heq] at hc
    refine Round.pos hc ?_
    rintro ⟨_, hcb⟩
    rw [hcb] at hlt
    exact Nat.lt_irrefl _ hlt

-- ## Stage 3: the stream
--
-- Iterating `descendRound` from a good engine (by structural recursion on the round number) gives
-- a permanent stream all of whose engines are good. Every K-free head-divergent term is a good
-- engine (`GoodEng.ofTerm`), so Theorems B and C (`ItemGrowth.lean`) hold for every such term.

/-- The descent from a good engine: engine `k` and the item made in round `k` (item `0` is the starting bottom). -/
def descent (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) : Nat → GoodEng × Term
  | 0 => (e₀, e₀.b)
  | k + 1 => descendRound O htop (descent O htop e₀ k).1

/-- Operators, bottoms and items of the descent, as sequences. -/
def dG (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) (k : Nat) : Term := (descent O htop e₀ k).1.G
def db (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) (k : Nat) : Term := (descent O htop e₀ k).1.b
def dc (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) (k : Nat) : Term := (descent O htop e₀ k).2

/-- The descent is a permanent stream in the sense of `ItemGrowth.lean`. -/
theorem descent_isStream (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) :
    IsStream (dG O htop e₀) (db O htop e₀) (dc O htop e₀) := by
  intro k
  exact descendRound_round O htop (descent O htop e₀ k).1

/-- Every engine of the descent is head-divergent and K-free. -/
theorem descent_good (O : HnfOracle) (htop : TopTerm) (e₀ : GoodEng) (k : Nat) :
    KFree (eng (dG O htop e₀) (db O htop e₀) k) ∧ NoHnf (eng (dG O htop e₀) (db O htop e₀) k) :=
  (descent O htop e₀ k).1.good

/-- A K-free head-divergent term is a good engine (it is an application, being of spine length ≥ 3). -/
def GoodEng.ofTerm {E : Term} (hK : KFree E) (hE : NoHnf E) : GoodEng where
  G := (split E).1
  b := (split E).2
  good := by
    have h := split_eq hE.self
    rw [h] at hK hE
    exact ⟨hK, hE⟩

theorem GoodEng.ofTerm_eng {E : Term} (hK : KFree E) (hE : NoHnf E) :
    app (GoodEng.ofTerm hK hE).G (GoodEng.ofTerm hK hE).b = E :=
  (split_eq hE.self).symm

/-- **The descent** (notes §5), machine-checked relative to an hnf oracle and top termination: every K-free
head-divergent term is the engine `E_0` of a permanent stream all of whose engines are head-divergent and K-free. -/
theorem exists_stream (O : HnfOracle) (htop : TopTerm) {E : Term} (hK : KFree E) (hE : NoHnf E) :
    ∃ G b c, IsStream G b c ∧ eng G b 0 = E ∧ (∀ k, NoHnf (eng G b k)) ∧ (∀ k, KFree (eng G b k)) :=
  ⟨dG O htop (GoodEng.ofTerm hK hE), db O htop (GoodEng.ofTerm hK hE), dc O htop (GoodEng.ofTerm hK hE),
    descent_isStream O htop _, GoodEng.ofTerm_eng hK hE,
    fun k => (descent_good O htop _ k).2, fun k => (descent_good O htop _ k).1⟩

/-- **Theorem B for terms**: modulo Waldmann's no-spiral theorem, the permanent items of every K-free
head-divergent term are unbounded. -/
theorem items_unbounded_of_noHnf (O : HnfOracle) (htop : TopTerm) (h14 : ∀ t, KFree t → ¬ ArgSpiral t)
    {E : Term} (hK : KFree E) (hE : NoHnf E) :
    ∃ G b c, IsStream G b c ∧ eng G b 0 = E ∧ ¬ ∃ N, ∀ k, leafCount (c k) ≤ N := by
  obtain ⟨G, b, c, hs, h0, _, hk⟩ := exists_stream O htop hK hE
  exact ⟨G, b, c, hs, h0, hs.items_unbounded (hk 0) h14⟩

/-- **Theorem C for terms**: an engine recurrence `E_j ~ E_{j+p}` of the descent of `E` makes every later
item joinable with the item one period on. -/
theorem item_periodic_of_noHnf (O : HnfOracle) (htop : TopTerm) {E : Term} (hK : KFree E) (hE : NoHnf E) :
    ∃ G b c, IsStream G b c ∧ eng G b 0 = E ∧
      ∀ j p, 0 < p → Joinable (eng G b j) (eng G b (j + p)) → ∀ i, j < i → Joinable (c i) (c (i + p)) := by
  obtain ⟨G, b, c, hs, h0, hno, _⟩ := exists_stream O htop hK hE
  exact ⟨G, b, c, hs, h0, fun _ _ hp hrec => hs.item_periodic_from hno hrec hp⟩
