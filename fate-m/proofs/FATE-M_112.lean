import Mathlib

theorem right_inverse_of_unique_left_inverse {R : Type*} [Ring R] {a b : R} (h₁ : b * a = 1)
    (h₂ : ∀ c : R, c * a = 1 → c = b) : a * b = 1 := by
  have hb' : (b + (1 - a * b)) * a = 1 := by
    rw [add_mul, sub_mul, mul_assoc a b a, h₁, mul_one, one_mul]
    simp
  have heq : b + (1 - a * b) = b := h₂ _ hb'
  have h0 : (1 : R) - a * b = 0 := by
    have := congrArg (fun x => x - b) heq
    simpa using this
  exact (sub_eq_zero.mp h0).symm
