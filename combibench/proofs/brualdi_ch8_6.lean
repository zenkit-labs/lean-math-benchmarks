import Mathlib

abbrev brualdi_ch8_6_solution : ℕ → ℝ :=
  fun n => ((n * (4 * n ^ 2 + 3 * n + 17) / 6 + 3 : ℕ) : ℝ)

/--
Let the sequence $h_{0}, h_{1}, \ldots, h_{n}, \ldots$ be defined by $h_{n}=2 n^{2}-n+3,(n \geq 0)$. Find a formula for $\sum_{k=0}^{n} h_{k}$.
-/
theorem brualdi_ch8_6 (n : ℕ) (h : ℕ → ℝ) (h' : ∀ i, h i = 2 * i ^ 2 - i + 3) :
    ∑ i ∈ Finset.range (n + 1), h i = brualdi_ch8_6_solution n := by
  have hdvd : ∀ k : ℕ, 6 ∣ k * (4 * k ^ 2 + 3 * k + 17) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + 2 * k ^ 2 + 3 * k + 4, ?_⟩
      have hexp : (k + 1) * (4 * (k + 1) ^ 2 + 3 * (k + 1) + 17) =
          k * (4 * k ^ 2 + 3 * k + 17) + 6 * (2 * k ^ 2 + 3 * k + 4) := by ring
      rw [hexp, hm]
      ring
  have hmul : ∀ k : ℕ, (6 : ℝ) * brualdi_ch8_6_solution k =
      4 * (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 18 := by
    intro k
    have hnat : 6 * (k * (4 * k ^ 2 + 3 * k + 17) / 6 + 3) =
        4 * k ^ 3 + 3 * k ^ 2 + 17 * k + 18 := by
      rw [Nat.mul_add, Nat.mul_div_cancel' (hdvd k)]
      ring
    have hreal : ((6 * (k * (4 * k ^ 2 + 3 * k + 17) / 6 + 3) : ℕ) : ℝ) =
        ((4 * k ^ 3 + 3 * k ^ 2 + 17 * k + 18 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [brualdi_ch8_6_solution] using hreal
  have h6 : (6 : ℝ) * ∑ i ∈ Finset.range (n + 1), h i =
      4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 17 * (n : ℝ) + 18 := by
    induction n with
    | zero =>
      simp [h']
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, h' (n + 1)]
      push_cast
      ring
  linarith [hmul n]
