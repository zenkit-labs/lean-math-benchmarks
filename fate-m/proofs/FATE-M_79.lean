import Mathlib

/--
Show that $x^{3}-2$ has only one real root.
-/
theorem Real.existUnique_pow_three_eq_two : ∃! x : ℝ, x ^ 3 = 2 := by
  have hcont : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
  have hmem : (2 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3) 0) ((fun x : ℝ => x ^ 3) 2) := by
    norm_num
  obtain ⟨a, ha⟩ := intermediate_value_univ (0 : ℝ) (2 : ℝ) hcont hmem
  have ha' : a ^ 3 = 2 := by simpa using ha
  refine ⟨a, ha', ?_⟩
  intro y hy
  have hdiff : a ^ 3 - y ^ 3 = (a - y) * (a ^ 2 + a * y + y ^ 2) := by ring
  have hprod : (a - y) * (a ^ 2 + a * y + y ^ 2) = 0 := by
    rw [← hdiff, ha', hy]
    norm_num
  rcases mul_eq_zero.mp hprod with h1 | h2
  · linarith
  · have hyne : y ≠ 0 := by
      intro h0
      rw [h0] at hy
      norm_num at hy
    have hy2pos : 0 < y ^ 2 := sq_pos_of_ne_zero hyne
    have hqeq : a ^ 2 + a * y + y ^ 2 = (a + y / 2) ^ 2 + (3 / 4) * y ^ 2 := by
      ring
    have hqpos : 0 < a ^ 2 + a * y + y ^ 2 := by
      rw [hqeq]
      positivity
    linarith
