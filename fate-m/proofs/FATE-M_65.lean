import Mathlib

/--
Prove that in a group, every element has exactly one inverse.
-/
theorem existUnique_inverse {G : Type*} [Group G] {g : G} : ∃! (h : G), g * h = 1 ∧ h * g = 1 := by
  refine ⟨g⁻¹, ⟨mul_inv_cancel g, inv_mul_cancel g⟩, ?_⟩
  rintro h ⟨h1, _⟩
  calc h = 1 * h := (one_mul h).symm
    _ = (g⁻¹ * g) * h := by rw [inv_mul_cancel]
    _ = g⁻¹ * (g * h) := by rw [mul_assoc]
    _ = g⁻¹ := by rw [h1, mul_one]