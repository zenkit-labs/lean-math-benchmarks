import Mathlib

/-
Show that $x^2 + y^2 + z^2 + t^2 \ge xyzt$ for any positive real numbers $x, y, z, t$ that satisfy $2(x + y + z + t) \ge xyzt$.
-/
theorem PBBasic002
    (x y z t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (H : x * y * z * t ≤ 2 * (x + y + z + t)) :
    x * y * z * t ≤ x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 := by
  set p : ℝ := x * y * z * t with hp_def
  set S : ℝ := x + y + z + t with hS_def
  set q : ℝ := x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 with hq_def
  have hp_pos : 0 < p := by rw [hp_def]; positivity
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  -- Cauchy-type inequality: 4 q ≥ S².
  have hS2 : S ^ 2 ≤ 4 * q := by
    rw [hS_def, hq_def]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - t),
      sq_nonneg (y - z), sq_nonneg (y - t), sq_nonneg (z - t)]
  have hH : p ≤ 2 * S := by simpa [hp_def, hS_def, mul_assoc] using H
  -- Product bound: q² ≥ 16 p.
  have hq2 : 16 * p ≤ q ^ 2 := by
    have h1 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have h2 : 2 * (z * t) ≤ z ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (z - t)]
    have hsum : 2 * (x * y + z * t) ≤ q := by
      rw [hq_def]; linarith
    have hxy : 0 < x * y := mul_pos hx hy
    have hzt : 0 < z * t := mul_pos hz ht
    have hmul : 0 ≤ (q - 2 * (x * y + z * t)) * (q + 2 * (x * y + z * t)) :=
      mul_nonneg (by linarith) (by linarith [hsum])
    have hsdiff : 0 ≤ (x * y - z * t) ^ 2 := sq_nonneg _
    have hp_eq : p = (x * y) * (z * t) := by rw [hp_def]; ring
    nlinarith [hmul, hsdiff, hp_eq]
  by_cases hp16 : p ≤ 16
  · have hp_sq : p ^ 2 ≤ 16 * p := by
      have hnon : 0 ≤ p * (16 - p) := mul_nonneg (le_of_lt hp_pos) (by linarith)
      nlinarith
    have hsq : p ^ 2 ≤ q ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (le_of_lt hq_pos)
  · have hp_gt : 16 < p := by linarith
    have hS_lower : p / 2 ≤ S := by linarith
    have hmulS : 0 ≤ (S - p / 2) * (S + p / 2) := by
      apply mul_nonneg
      · linarith
      · linarith [hp_pos]
    have hp2 : 16 * p ≤ p ^ 2 := by
      have hnon : 0 ≤ p * (p - 16) := mul_nonneg (le_of_lt hp_pos) (by linarith)
      nlinarith
    nlinarith [hS2, hmulS, hp2]
