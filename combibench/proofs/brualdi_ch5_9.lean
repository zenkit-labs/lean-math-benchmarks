import Mathlib

abbrev brualdi_ch5_9_solution : ℕ → ℤ := fun n => (-9 : ℤ) ^ n

/--
Evaluate the sum $\sum_{k=0}^{n}(-1)^{k}\binom{n}{k} 10^{k}$.
-/
theorem brualdi_ch5_9 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k) * 10 ^ k =
    brualdi_ch5_9_solution n := by
  rw [brualdi_ch5_9_solution]
  have h := add_pow (-10 : ℤ) 1 n
  rw [show (-10 : ℤ) + 1 = -9 by norm_num] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [show (-10 : ℤ) ^ k = (-1 : ℤ) ^ k * 10 ^ k by exact neg_pow (10 : ℤ) k]
  simp only [one_pow, mul_one]
  ring
