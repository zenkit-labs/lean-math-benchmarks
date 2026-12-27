import Mathlib

noncomputable section

abbrev brualdi_ch7_15_solution : PowerSeries ℝ :=
  (PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * ((1 - PowerSeries.X) ^ 4)⁻¹

private lemma poly_expand4 {R : Type*} [CommRing R] (f x : R) :
    f * (1 - x) ^ 4 =
      f - (f * x ^ 1) * 4 + (f * x ^ 2) * 6 - (f * x ^ 3) * 4 + f * x ^ 4 := by
  ring

private lemma rhs_expand4 {R : Type*} [CommRing R] (x : R) :
    x + 4 * x ^ 2 + x ^ 3 = x ^ 1 + x ^ 2 * 4 + x ^ 3 := by
  ring

private lemma cube_diff4 (x : ℝ) :
    (x + 4) ^ 3 - (x + 3) ^ 3 * 4 + (x + 2) ^ 3 * 6 - (x + 1) ^ 3 * 4 + x ^ 3 = 0 := by
  ring

/--
Determine the generating function for the sequence of cubes \[ 0, 1, 8, \ldots, n^{3}, \ldots \]
-/
theorem brualdi_ch7_15 : PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3) = brualdi_ch7_15_solution := by
  unfold brualdi_ch7_15_solution
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℝ) ^ 4) ≠ 0 := by
    simp only [map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow,
      ne_eq, one_ne_zero, not_false_eq_true]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst]
  generalize hf : PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3) = f
  have hcf : ∀ m, PowerSeries.coeff m f = (m : ℝ) ^ 3 := fun m => by
    rw [← hf, PowerSeries.coeff_mk]
  rw [poly_expand4, rhs_expand4]
  have hc4 : (4 : PowerSeries ℝ) = PowerSeries.C (4 : ℝ) := (map_ofNat PowerSeries.C 4).symm
  have hc6 : (6 : PowerSeries ℝ) = PowerSeries.C (6 : ℝ) := (map_ofNat PowerSeries.C 6).symm
  rw [hc4, hc6]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, hcf]
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 =>
      have h1 : 1 ≤ k + 4 := by omega
      have h2 : 2 ≤ k + 4 := by omega
      have h3 : 3 ≤ k + 4 := by omega
      have h4 : 4 ≤ k + 4 := by omega
      have hne1 : k + 4 ≠ 1 := by omega
      have hne2 : k + 4 ≠ 2 := by omega
      have hne3 : k + 4 ≠ 3 := by omega
      simp only [h1, h2, h3, h4, hne1, hne2, hne3, ↓reduceIte]
      rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
      push_cast
      simpa using cube_diff4 (k : ℝ)

end
