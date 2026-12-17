-- Stage 550 (review B1): META-LEVEL CONSISTENCY CHECK, not a project theorem. Outside the library: not imported by
-- `CombinatorCalculusPlayground.lean` or `Audit.lean`, so the library's no-Classical rule is untouched.
--
-- The repaired `HnfOracle` (Descent.lean; specification over K-free terms) is inhabited — classically, by choosing an
-- hnf reached by head steps when one exists, and with `none_spec` from the head-normalisation theorem
-- `headSteps_of_hnf`. So the hypothesis `O : HnfOracle` of Theorem B / C for terms, `exists_stream`, `exposure_*` and
-- `Q10.q10_iff` is satisfiable and those theorems are not vacuous through it. (The pre-fix type is empty:
-- `HnfOracleAll.empty`.) Expected axioms: [propext, Classical.choice, Quot.sound].
-- Checked by probes/test_stage550_oracle.py with `lake env lean probes/lean_checks/OracleNonempty.lean`.
import CombinatorCalculusPlayground.Universality.Descent
import CombinatorCalculusPlayground.Universality.HeadNorm

namespace OracleCheck

/-- a classical hnf oracle on K-free terms. -/
noncomputable def oracleWitness : HnfOracle := by
  classical
  exact {
    hnf := fun t => if h : ∃ w, HeadSteps t w ∧ spineLength w ≤ 2 then some (Classical.choose h) else none
    some_spec := by
      intro t h _ e
      by_cases hx : ∃ w, HeadSteps t w ∧ spineLength w ≤ 2
      · simp only [hx, dif_pos] at e
        cases e; exact Classical.choose_spec hx
      · simp only [hx, dif_neg, not_false_eq_true] at e; cases e
    none_spec := by
      intro t hk e w hw
      by_cases hx : ∃ w, HeadSteps t w ∧ spineLength w ≤ 2
      · simp only [hx, dif_pos] at e; cases e
      · refine Nat.lt_of_not_le fun hlt => hx ?_
        exact headSteps_of_hnf hk hw (by omega) }

/-- **the repaired oracle hypothesis is satisfiable** (meta-level, classical). -/
theorem oracle_nonempty : Nonempty HnfOracle := ⟨oracleWitness⟩

end OracleCheck

#print axioms OracleCheck.oracle_nonempty
