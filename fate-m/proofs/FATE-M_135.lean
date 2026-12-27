import Mathlib

open BigOperators

theorem Finset.sum_cubic (n : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), i ^ 3) : ℚ) =
    ((n : ℚ) ^ 4 / 4) + ((n : ℚ) ^ 3 / 2) + ((n : ℚ) ^ 2 / 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      rw [ih]
      push_cast
      ring
