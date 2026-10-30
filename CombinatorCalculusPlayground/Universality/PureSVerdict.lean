--! # Stage 411: the pure-S verdict, at the Simulation class
-- The program's pinned question is: does pure S host a `Simulation` of a universal
-- reference system? Two pieces have been in the repository for a long time without
-- being composed:
--
--   * Goal 3 (`stepsDecidable`, Decidability.lean): reachability between pure
--     S-terms is DECIDABLE, by an executable, certified procedure;
--   * Stage 116 (`Simulation.transferDecidable`, Defs.lean): reachability is
--     EQUIVALENT across a Simulation (`fwd_steps` one way, `bwd` the other), so a
--     decision procedure for the host's reachability decides the source's.
--
-- This module composes them. `Simulation.decideSourceReach` turns ANY Simulation into
-- pure S into an executable decision procedure for the source's reachability, and
-- `tagHaltingDecider` / `finTagHaltingDecider` turn a Simulation of a finite-alphabet
-- tag system into pure S into an executable decision procedure for that tag system's
-- HALTING problem (a tag word normalizes iff it reaches one of the finitely many short
-- words, `RS.Tag.normalizes_iff`).
--
-- ## What is pinned here, and what is external
-- PINNED (machine-checked, footprint `[propext, Quot.sound]`, build-enforced in
-- Audit.lean): every transfer below. Each is a `def` producing a `Decidable` value, not
-- a `theorem` — stated as a Prop the content would evaporate (`p ∨ ¬ p` is classically
-- free). The content IS the executable term.
--
-- EXTERNAL (cited, not machine-checked — this repository has no computability theory):
--   * Minsky 1961 / Cocke–Minsky 1964: there is a 2-tag system over a finite alphabet
--     whose halting problem is undecidable. So no COMPUTABLE Simulation of such a tag
--     system into pure S exists: `finTagHaltingDecider` would compute its halting.
--     Since `UniversalNorm` and `UniversalConv` both require a Simulation
--     (`UniversalNorm.toReach`, `UniversalConv.toReach`), all three pinned cells
--     `Universal* (RS.Tag T) RS.PureS` are refuted together for any such T.
--   * Waldmann 2000 ("The Combinator S"): pure-S normalization is decidable. Taken as
--     an explicit hypothesis `hW` in `normTransfer`, which then kills every computable
--     normalization-preserving encoding of a source with undecidable halting — no
--     Simulation structure needed, a bare encoder suffices.
--   * The word problem for CL(S) is OPEN (Waldmann 2000; Barendregt–Endrullis–Klop–
--     Waldmann 2017). `convTransfer` takes its decidability as an explicit hypothesis
--     `hC`; the bare-encoder convertibility cell is the one sense in which "S encodes a
--     universal computer" remains undecided, and it is EQUIVALENT to undecidability of
--     that word problem.
--
-- ## The computability pin, made concrete
-- The repository cannot state "enc is computable". But it can observe axiom footprints:
-- a closed Lean term free of `Classical.choice` is a program, and `#print axioms` is
-- build-enforced. So the pin is: a Simulation whose own footprint is choice-free yields
-- a choice-free decider (`decideSourceReach` adds nothing but `[propext, Quot.sound]`).
-- The contrast is also pinned (Audit.lean): `bareEncNorm_trivial`'s oracle encoder — the
-- 2007-dispute cheat — DOES carry `Classical.choice`. The non-computable encoding is
-- exactly the one the footprint flags.
import CombinatorCalculusPlayground.Decidability
import CombinatorCalculusPlayground.Universality.Taxonomy

open Term

-- ## 1. Pure-S reachability as an RS-level `Decidable`

/-- Goal 3, lifted to the `RS.PureS` carrier (terms with their K-freeness certificate). -/
def RS.PureS.stepsDecidable (a b : RS.PureS.Carrier) : Decidable (RS.PureS.Steps a b) :=
  @decidable_of_iff _ _ (RS.PureS_steps_iff (a := a) (b := b)).symm
    (_root_.stepsDecidable (t := a.val) (u := b.val) a.property)

-- ## 2. The transfer: any Simulation into pure S decides its source

/-- **Any Simulation into pure S decides the reachability of its source.** The
composite of Goal 3 and Stage 116. An executable procedure, uniform in the
Simulation. -/
def Simulation.decideSourceReach {A : RS} (S : Simulation A RS.PureS) :
    ∀ a a' : A.Carrier, Decidable (A.Steps a a') :=
  S.transferDecidable RS.PureS.stepsDecidable

-- ## 3. All three pinned cells share the Simulation obstruction

/-- Normalization-based universality requires a Simulation. -/
theorem UniversalNorm.toReach {R B : RS} (h : UniversalNorm R B) : UniversalReach R B := by
  obtain ⟨S, _⟩ := h
  exact ⟨S⟩

/-- Convertibility-based universality requires a Simulation. -/
theorem UniversalConv.toReach {R B : RS} (h : UniversalConv R B) : UniversalReach R B := by
  obtain ⟨S, _⟩ := h
  exact ⟨S⟩

-- ## 4. Tag halting from tag reachability
-- A tag system's normal forms are exactly its short words, and over a finite alphabet
-- there are finitely many of those — so halting is a finite disjunction of reachability
-- questions.

/-- The normal forms of a tag system: the empty word, or any word shorter than the
deletion number. -/
theorem RS.Tag.normalForm_iff (T : TagSystem) (w : List T.Sym) :
    (RS.Tag T).NormalForm w ↔ w = [] ∨ w.length < T.m := by
  constructor
  · intro hnf
    cases w with
    | nil => exact Or.inl rfl
    | cons a rest =>
      right
      rcases Nat.lt_or_ge (a :: rest).length T.m with hlt | hge
      · exact hlt
      · exact absurd ⟨(a :: rest).drop T.m ++ T.rule a, a, rest, rfl, hge, rfl⟩ hnf
  · rintro h ⟨w', a, rest, hw, hlen, _⟩
    rcases h with h | h
    · subst h; cases hw
    · omega

/-- All words of length ≤ k over the symbol list. -/
def wordsUpTo {α : Type} (syms : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: (syms.flatMap fun s => (wordsUpTo syms k).map (s :: ·))

theorem mem_wordsUpTo {α : Type} {syms : List α} (hc : ∀ s, s ∈ syms) :
    ∀ {k : Nat} {w : List α}, w ∈ wordsUpTo syms k ↔ w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro w
    simp only [wordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ k ih =>
    intro w
    simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (rfl | ⟨s, _, v, hv, rfl⟩)
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih.mp hv)
    · intro hlen
      cases w with
      | nil => exact Or.inl rfl
      | cons s v =>
        right
        refine ⟨s, hc s, v, ih.mpr ?_, rfl⟩
        simp only [List.length_cons] at hlen
        omega

/-- The finite list of halting (normal-form) words of a tag system over the symbol
list: all words of length ≤ m − 1. For m = 0 this is `[[]]`, which is correct — a
tag system that deletes nothing is stuck exactly on the empty word. -/
def RS.Tag.haltWords (T : TagSystem) (syms : List T.Sym) : List (List T.Sym) :=
  wordsUpTo syms (T.m - 1)

theorem RS.Tag.mem_haltWords (T : TagSystem) {syms : List T.Sym} (hc : ∀ s, s ∈ syms)
    (w : List T.Sym) : w ∈ RS.Tag.haltWords T syms ↔ (RS.Tag T).NormalForm w := by
  rw [RS.Tag.haltWords, mem_wordsUpTo hc, RS.Tag.normalForm_iff]
  constructor
  · intro h
    cases hm : T.m with
    | zero =>
      left
      rw [hm] at h
      simp only [Nat.zero_sub, Nat.le_zero, List.length_eq_zero_iff] at h
      exact h
    | succ m => right; omega
  · rintro (h | h)
    · subst h; simp
    · omega

/-- **A tag word normalizes iff it reaches one of the finitely many halting words.** -/
theorem RS.Tag.normalizes_iff (T : TagSystem) (syms : List T.Sym) (hc : ∀ s, s ∈ syms)
    (w : List T.Sym) :
    (RS.Tag T).Normalizes w ↔ ∃ w' ∈ RS.Tag.haltWords T syms, (RS.Tag T).Steps w w' := by
  constructor
  · rintro ⟨w', hsteps, hnf⟩
    exact ⟨w', (RS.Tag.mem_haltWords T hc w').mpr hnf, hsteps⟩
  · rintro ⟨w', hmem, hsteps⟩
    exact ⟨w', hsteps, (RS.Tag.mem_haltWords T hc w').mp hmem⟩

/-- Decidable reachability for a finite-alphabet tag system decides its halting. No
classical reasoning: the halting words form a concrete list. -/
def RS.Tag.decideNormalizes (T : TagSystem) (syms : List T.Sym) (hc : ∀ s, s ∈ syms)
    (hd : ∀ w w', Decidable ((RS.Tag T).Steps w w')) :
    ∀ w, Decidable ((RS.Tag T).Normalizes w) := fun w =>
  @decidable_of_iff _ _ (RS.Tag.normalizes_iff T syms hc w).symm
    (@List.decidableBEx _ _ (fun w' => hd w w') _)

-- ## 5. The headline composites

/-- **A Simulation of a finite-alphabet tag system into pure S decides that tag system's
halting problem.** Executable. By Minsky 1961 / Cocke–Minsky 1964 (external) some 2-tag
system has undecidable halting; for that system no computable such Simulation can
exist. -/
def tagHaltingDecider (T : TagSystem) (syms : List T.Sym) (hc : ∀ s, s ∈ syms)
    (S : Simulation (RS.Tag T) RS.PureS) :
    ∀ w, Decidable ((RS.Tag T).Normalizes w) :=
  RS.Tag.decideNormalizes T syms hc S.decideSourceReach

/-- Every `Fin n` is in `List.finRange n`. -/
theorem mem_finRange_self (n : Nat) (i : Fin n) : i ∈ List.finRange n := by
  simp

/-- The same, specialised to the repository's universal reference class (Stage 79's
`Fin n`-alphabet 2-tag systems, every one of which is hosted by SK via `finTagInSK`).
Pure S hosts none of them with undecidable halting. -/
def finTagHaltingDecider (n : Nat) (rule : Fin n → List (Fin n))
    (S : Simulation (RS.Tag ⟨Fin n, 2, rule⟩) RS.PureS) :
    ∀ w, Decidable ((RS.Tag ⟨Fin n, 2, rule⟩).Normalizes w) :=
  tagHaltingDecider ⟨Fin n, 2, rule⟩ (List.finRange n) (mem_finRange_self n) S

-- ## 6. The Norm and Conv cells, with their external inputs as explicit hypotheses

/-- **The normalization cell.** `hW` is Waldmann 2000 (pure-S normalization is
decidable) — EXTERNAL, taken as a hypothesis. Given it, a bare normalization-preserving
encoder (no Simulation structure at all) decides the source's halting; so no computable
such encoder exists for a source with undecidable halting. -/
def normTransfer {A : RS} (enc : A.Carrier → RS.PureS.Carrier)
    (h : PreservesNormalizes A RS.PureS enc)
    (hW : ∀ t, Decidable (RS.PureS.Normalizes t)) :
    ∀ a, Decidable (A.Normalizes a) := fun a =>
  @decidable_of_iff _ _ (h a).symm (hW (enc a))

/-- **The convertibility cell.** `hC` is decidability of the word problem for CL(S) —
OPEN (Waldmann 2000; Barendregt–Endrullis–Klop–Waldmann 2017), taken as a hypothesis.
If it holds, no computable convertibility-preserving encoder of a source with
undecidable convertibility exists; if some such encoder exists, the word problem is
undecidable. The bare-encoder Conv cell and the word problem are the same question. -/
def convTransfer {A : RS} (enc : A.Carrier → RS.PureS.Carrier)
    (h : PreservesConv A RS.PureS enc)
    (hC : ∀ t u, Decidable (RS.PureS.Conv t u)) :
    ∀ a a', Decidable (A.Conv a a') := fun a a' =>
  @decidable_of_iff _ _ (h a a').symm (hC (enc a) (enc a'))

-- ## 7. Sanity: the derived decider runs
-- The identity Simulation of pure S into itself, pushed through the transfer, decides
-- pure-S reachability — and does so by evaluation, not by proof.
#guard @decide _ (Simulation.decideSourceReach (Simulation.id RS.PureS)
  ⟨app3 S S S S, by decide⟩ ⟨app (app S S) (app S S), by decide⟩) = true
#guard @decide _ (Simulation.decideSourceReach (Simulation.id RS.PureS)
  ⟨app (app S S) (app S S), by decide⟩ ⟨app3 S S S S, by decide⟩) = false

-- Words of length ≤ 1 over two symbols: [], [true], [false].
#guard (wordsUpTo [true, false] 1).length = 3
#guard (wordsUpTo [true, false] 2).length = 7
-- A 2-tag system's halting words over {true, false}: the three short words.
#guard (RS.Tag.haltWords ⟨Bool, 2, fun a => [a]⟩ [true, false]).length = 3
