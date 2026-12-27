import Mathlib

/-- Formal disproof of `combibench::brualdi_ch5_26`:
At `n = 1, k = 1`, LHS = `C(1,1) * C(1,0) = 1`, whereas RHS = `(1/2) * C(3,2) - C(2,1) = -1/2`.
(The intended formula has `+ C(2n, n)` or `C(2n, n+1)`, not minus `C(2n, n)`.) -/
theorem brualdi_ch5_26_disproof :
    ¬ (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      (∑ k ∈ Finset.Icc 1 n, Nat.choose n k * Nat.choose n (k - 1) : ℚ) =
      (1 / 2 : ℚ) * Nat.choose (2 * n + 1) (n + 1) - Nat.choose (2 * n) n) := by
  intro h
  have h1 := h 1 1 le_rfl le_rfl
  norm_num [Finset.Icc_self] at h1

#print axioms brualdi_ch5_26_disproof
