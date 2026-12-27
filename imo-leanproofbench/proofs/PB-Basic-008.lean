import Mathlib

/-
Let $a,b,c$ be positive reals such that $a+b+c = 1$, prove that $\sqrt{a}+\sqrt{b}+\sqrt{c} \geq 3\sqrt{3}(ab+bc+ca)$.
-/

private lemma pointwise_bound {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (3 * √3 / 2) * (a - a ^ 2) ≤ √a := by
  let t : ℝ := √a
  have ht0 : 0 ≤ t := by positivity
  have htpos : 0 < t := Real.sqrt_pos.mpr ha
  have ht2 : t ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have ht1 : t ≤ 1 := by nlinarith
  have h3sq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub : 0 ≤ t - t ^ 3 := by nlinarith [sq_nonneg t, ht0, ht1]
  let L : ℝ := 3 * √3 * (t - t ^ 3)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    positivity
  have h4 : 0 ≤ 4 - 3 * t ^ 2 := by nlinarith [sq_nonneg t, ht0, ht1]
  have hpoly : 27 * t ^ 2 * (1 - t ^ 2) ^ 2 ≤ 4 := by
    have hfact : 4 - 27 * t ^ 2 * (1 - t ^ 2) ^ 2 = (3 * t ^ 2 - 1) ^ 2 * (4 - 3 * t ^ 2) := by ring
    have hnn : 0 ≤ (3 * t ^ 2 - 1) ^ 2 * (4 - 3 * t ^ 2) := by positivity
    linarith
  have hsq : L ^ 2 ≤ 4 := by
    have hLsq : L ^ 2 = 27 * t ^ 2 * (1 - t ^ 2) ^ 2 := by
      calc L ^ 2 = 9 * (√3) ^ 2 * (t - t ^ 3) ^ 2 := by dsimp [L]; ring
        _ = 9 * 3 * (t - t ^ 3) ^ 2 := by rw [h3sq]
        _ = 27 * t ^ 2 * (1 - t ^ 2) ^ 2 := by ring
    linarith
  have hLle : L ≤ 2 := by nlinarith [sq_nonneg (L - 2), hL0, hsq]
  have hmul : 3 * √3 * (t ^ 2 - t ^ 4) ≤ 2 * t := by
    have hmul' : L * t ≤ 2 * t := mul_le_mul_of_nonneg_right hLle ht0
    have heq : L * t = 3 * √3 * (t ^ 2 - t ^ 4) := by dsimp [L]; ring
    linarith
  have : (3 * √3 / 2) * (a - a ^ 2) ≤ t := by
    have hsubst : a - a ^ 2 = t ^ 2 - t ^ 4 := by
      rw [show a = t ^ 2 from ht2.symm]
      ring
    rw [hsubst]
    linarith
  simpa [t] using this

theorem PBBasic008
    (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (H : a + b + c = 1) :
    3 * √3 * (a * b + b * c + c * a) ≤ √a + √b + √c := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hpa := pointwise_bound ha ha1
  have hpb := pointwise_bound hb hb1
  have hpc := pointwise_bound hc hc1
  have hsum : (3 * √3 / 2) * ((a - a ^ 2) + (b - b ^ 2) + (c - c ^ 2)) ≤
      √a + √b + √c := by linarith
  have H2 : (a + b + c) ^ 2 = 1 := by rw [H]; norm_num
  have hident : (a - a ^ 2) + (b - b ^ 2) + (c - c ^ 2) = 2 * (a * b + b * c + c * a) := by
    linarith [show (a + b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + b * c + c * a) by ring, H, H2]
  rw [hident] at hsum
  linarith [hsum]
