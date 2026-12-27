import Mathlib

open Real

private lemma isAlgebraic_real_of_complex {x : ℝ}
    (hx : IsAlgebraic ℚ (x : ℂ)) : IsAlgebraic ℚ x := by
  rcases hx with ⟨p, hp, hpx⟩
  refine ⟨p, hp, ?_⟩
  apply Complex.ofReal_injective
  have h : ((Polynomial.aeval x p : ℝ) : ℂ) = Polynomial.aeval (x : ℂ) p := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p).symm
  rw [h, hpx, Complex.ofReal_zero]

/- Prove that $\sin 1^{\circ}$ is algebraic over $\mathbb{Q}$.-/
theorem isAlgebraic_sin_pi_div_180 : IsAlgebraic ℚ (sin (π / 180)) := by
  let z : ℂ := Complex.exp ((π : ℂ) * Complex.I / 180)
  have hzpow : z ^ 360 = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (360 : ℕ) * ((π : ℂ) * Complex.I / 180) = 2 * (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hz_int : IsIntegral ℚ z := by
    refine ⟨Polynomial.X ^ 360 - 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 1 (by norm_num)
    · simp [hzpow]
  have hI_int : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 (by norm_num)
    · simp [Complex.I_sq]
  have hsin_eq : (sin (π / 180) : ℂ) = algebraMap ℚ ℂ (-1 / 2) * (Complex.I * (z - z ^ 359)) := by
    have hz_inv : z⁻¹ = z ^ 359 := by
      apply inv_eq_of_mul_eq_one_right
      calc
        z * z ^ 359 = z ^ 360 := by ring
        _ = 1 := hzpow
    have hz_euler : z = (cos (π / 180) : ℂ) + (sin (π / 180) : ℂ) * Complex.I := by
      have harg : (π : ℂ) * Complex.I / 180 = ((π / 180 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      dsimp [z]
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hz_inv_euler : z⁻¹ = (cos (π / 180) : ℂ) - (sin (π / 180) : ℂ) * Complex.I := by
      dsimp [z]
      rw [← Complex.exp_neg]
      have harg : -((π : ℂ) * Complex.I / 180) = ((-(π / 180) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      ring
    rw [← hz_inv, hz_inv_euler, hz_euler]
    have hq : algebraMap ℚ ℂ (-1 / 2) = (-1 / 2 : ℂ) := by norm_num
    rw [hq]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcx_int : IsIntegral ℚ (sin (π / 180) : ℂ) := by
    rw [hsin_eq]
    exact isIntegral_algebraMap.mul (hI_int.mul (hz_int.sub (hz_int.pow 359)))
  exact isAlgebraic_real_of_complex hcx_int.isAlgebraic
