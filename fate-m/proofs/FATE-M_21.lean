import Mathlib

/--
In a field $F$, for $a\in F^\times, b\in F$, the equation $ax+b=0$ has a unique solution.
-/
theorem existUnique_linear_solution {F : Type*} [Field F] {a : Fˣ} {b : F} :
    ∃! x, a * x + b = 0 := by
  refine ⟨-((a⁻¹ : Fˣ) : F) * b, ?_, ?_⟩
  · simp [mul_assoc]
  · intro x hx
    have h : (a : F) * x = -b := by
      exact eq_neg_of_add_eq_zero_left hx
    calc
      x = ((a⁻¹ : Fˣ) : F) * ((a : F) * x) := by simp [mul_assoc]
      _ = -((a⁻¹ : Fˣ) : F) * b := by rw [h]; ring
