import Mathlib

/--
Let $R$ be a ring, \( \mathfrak{m} \) is an ideal in the Jacobson radical of \( R \),
and \( G_{1}, G_{2} \in R[x] \) are polynomials such that $G_1$ is monic.
If $G_i \mod \mathfrak{m}$ gnerate the unit ideal of $R/\mathfrak{m}[x]$,
then \( G_{1}, G_{2} \) together generate the unit ideal of \( R[x] \).
-/
theorem generate_unit_ideal_of_quotient (R : Type) [CommRing R] (m : Ideal R)
    (h_le_jac : m ≤ Ring.jacobson R) (G₁ G₂ : Polynomial R) (h_monic : G₁.Monic)
    (h_gen : Ideal.span {G₁.map (Ideal.Quotient.mk m), G₂.map (Ideal.Quotient.mk m)} = ⊤) :
    Ideal.span {G₁, G₂} = ⊤ := by
  classical
  by_cases hG1 : G₁.natDegree = 0
  · have h1 : G₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_monic hG1
    rw [Ideal.eq_top_iff_one, ← h1]
    exact Ideal.subset_span (by simp)
  set I : Ideal (Polynomial R) := Ideal.span {G₁, G₂}
  let M := Polynomial R ⧸ I
  -- M is finitely generated as an R-module
  have hM_fg : (⊤ : Submodule R M).FG := by
    refine ⟨(Finset.range G₁.natDegree).image (fun i => Ideal.Quotient.mk I (Polynomial.X ^ i)), ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdiv := Polynomial.modByMonic_add_div f h_monic
    have hmk : Ideal.Quotient.mk I f = Ideal.Quotient.mk I (f %ₘ G₁) := by
      conv_lhs => rw [← hdiv]
      rw [map_add, map_mul]
      have hG1_zero : Ideal.Quotient.mk I G₁ = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (by simp)
      simp [hG1_zero]
    rw [hmk]
    have hdeg : (f %ₘ G₁).natDegree < G₁.natDegree := by
      apply Polynomial.natDegree_modByMonic_lt f h_monic
      intro h1
      exact hG1 (by rw [h1, Polynomial.natDegree_one])
    by_cases hr : f %ₘ G₁ = 0
    · simp [hr]
    rw [(f %ₘ G₁).as_sum_range' G₁.natDegree hdeg]
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    have hsmul : Ideal.Quotient.mk I (Polynomial.monomial i ((f %ₘ G₁).coeff i)) =
        ((f %ₘ G₁).coeff i) • Ideal.Quotient.mk I (Polynomial.X ^ i) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ R I) ((f %ₘ G₁).coeff i) (Polynomial.X ^ i)
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  -- From h_gen, 1 is congruent mod I to a polynomial whose coefficients lie in m
  have h1_mem : (1 : Polynomial (R ⧸ m)) ∈
      Ideal.span {G₁.map (Ideal.Quotient.mk m), G₂.map (Ideal.Quotient.mk m)} := by
    rw [h_gen]; trivial
  rw [Ideal.mem_span_pair] at h1_mem
  obtain ⟨Pbar, Qbar, hPQ⟩ := h1_mem
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective Pbar
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective Qbar
  set H : Polynomial R := 1 - (P * G₁ + Q * G₂)
  have hH_map : H.map (Ideal.Quotient.mk m) = 0 := by
    simp only [H, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul, hPQ,
      sub_self]
  have hH_coeff : ∀ i, H.coeff i ∈ m := by
    intro i
    have hi : (H.map (Ideal.Quotient.mk m)).coeff i = 0 := by rw [hH_map, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hi
    exact hi
  -- Show ⊤ ≤ m • ⊤ as R-submodules of M
  have hle : (⊤ : Submodule R M) ≤ m • (⊤ : Submodule R M) := by
    intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hG1_zero : Ideal.Quotient.mk I G₁ = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have hG2_zero : Ideal.Quotient.mk I G₂ = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have hH_eq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I (f * H) := by
      simp only [H, mul_sub, mul_one, mul_add, map_sub, map_add, map_mul, hG1_zero, hG2_zero,
        mul_zero, add_zero, sub_zero]
    rw [hH_eq]
    have hfH_coeff : ∀ i, (f * H).coeff i ∈ m := by
      intro i
      have hi : ((f * H).map (Ideal.Quotient.mk m)).coeff i = 0 := by
        rw [Polynomial.map_mul, hH_map, mul_zero, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hi
      exact hi
    rw [(f * H).as_sum_range, map_sum]
    apply Submodule.sum_mem
    intro i _
    have hsmul : Ideal.Quotient.mk I (Polynomial.monomial i ((f * H).coeff i)) =
        ((f * H).coeff i) • Ideal.Quotient.mk I (Polynomial.X ^ i) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      exact map_smul (Ideal.Quotient.mkₐ R I) ((f * H).coeff i) (Polynomial.X ^ i)
    rw [hsmul]
    exact Submodule.smul_mem_smul (hfH_coeff i) trivial
  have hbot : (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (⊤ : Submodule R M) hM_fg hle
      (h_le_jac.trans_eq Ideal.jacobson_bot.symm)
  have h1_zero : (Ideal.Quotient.mk I 1 : M) = 0 := by
    have : (Ideal.Quotient.mk I 1 : M) ∈ (⊥ : Submodule R M) := by
      rw [← hbot]; trivial
    simpa using this
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1_zero
  exact (Ideal.eq_top_iff_one I).mpr h1_zero
