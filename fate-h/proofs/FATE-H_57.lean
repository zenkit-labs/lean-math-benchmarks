import Mathlib

/- If $F$ is a field that is not perfect, show that $F$ has a nontrivial purely inseparable
extension.-/
theorem exists_isPurelyInseparable_and_bot_lt {F : Type} [Field F] (h : ¬ PerfectField F) :
    ∃ E : IntermediateField F (AlgebraicClosure F), IsPurelyInseparable F E ∧ ⊥ < E := by
  let E : IntermediateField F (AlgebraicClosure F) := perfectClosure F (AlgebraicClosure F)
  have hE : IsPurelyInseparable F E := inferInstance
  have hne : E ≠ ⊥ := by
    intro hbot
    exact h (perfectField_of_perfectClosure_eq_bot F (AlgebraicClosure F) hbot)
  exact ⟨E, hE, lt_of_le_of_ne bot_le hne.symm⟩
