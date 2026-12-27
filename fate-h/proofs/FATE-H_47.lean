import Mathlib

open Algebra

open scoped IntermediateField

private lemma irreducible_X_pow_nine_sub_three :
    Irreducible (Polynomial.X ^ 9 - Polynomial.C (3 : ℚ)) := by
  let fZ : Polynomial ℤ := Polynomial.X ^ 9 - Polynomial.C 3
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C 3 (by norm_num)
  have hfZ_deg : fZ.degree = 9 := Polynomial.degree_X_pow_sub_C (by norm_num) 3
  have hfZ_irred : Irreducible fZ := by
    let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
    have hP_prime : P.IsPrime := by
      rw [Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)]
      exact Int.prime_iff_natAbs_prime.mpr (by norm_num)
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      rw [hfZ_deg] at hn
      have hn9 : n < 9 := WithBot.coe_lt_coe.mp hn
      rw [Ideal.mem_span_singleton]
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hn_ne9 : n ≠ 9 := by omega
      rw [if_neg hn_ne9]
      split_ifs <;> norm_num
    · rw [hfZ_deg]; decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [fZ]
      norm_num
    · exact hfZ_monic.isPrimitive
  have hcast : fZ.map (Int.castRingHom ℚ) = Polynomial.X ^ 9 - Polynomial.C (3 : ℚ) := by
    rw [show fZ = Polynomial.X ^ 9 - Polynomial.C 3 from rfl,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [← hcast]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp
    hfZ_irred

/-- Let $\zeta$ be a primitive $9$-th root of unity in $\mathbb{C}$, so $\zeta^9 = 1$, and let
$\omega = \zeta^3$ be a primitive $3$-rd root of unity, so $\omega^3 = 1$. If $\alpha^3 = 3$,
show that $\alpha$ is not a cube in $\mathbb{Q}(\zeta)$. -/
theorem not_exists_eq_pow_three_of_pow_three_eq_three (α : ℂ) (hα : α ^ 3 = 3) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ 9) : ¬ ∃ β : ℚ⟮ζ⟯, α = β ^ 3 := by
  rintro ⟨β, hβ⟩
  let g : Polynomial ℚ := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
  have hg_monic : g.Monic := by
    have hlt : (Polynomial.X ^ 3 + 1 : Polynomial ℚ).degree < (Polynomial.X ^ 6 : Polynomial ℚ).degree := by
      have h1 : (Polynomial.X ^ 3 + 1 : Polynomial ℚ).degree ≤ 3 := by
        refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans Polynomial.degree_one_le (by decide)
      exact lt_of_le_of_lt h1 (by simp; decide)
    have : g = Polynomial.X ^ 6 + (Polynomial.X ^ 3 + 1) := by ring
    rw [this]
    exact (Polynomial.monic_X_pow 6).add_of_left hlt
  have hg_natDeg : g.natDegree = 6 := by
    have hlt : (Polynomial.X ^ 3 + 1 : Polynomial ℚ).natDegree < (Polynomial.X ^ 6 : Polynomial ℚ).natDegree := by
      have h1 : (Polynomial.X ^ 3 + 1 : Polynomial ℚ).natDegree ≤ 3 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · simp
      simp only [Polynomial.natDegree_X_pow]
      omega
    have : g = Polynomial.X ^ 6 + (Polynomial.X ^ 3 + 1) := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hζ_root : Polynomial.aeval ζ g = 0 := by
    have h9 : ζ ^ 9 = 1 := hζ.pow_eq_one
    have h3 : ζ ^ 3 ≠ 1 := by
      intro h3
      have hdvd : 9 ∣ 3 := hζ.dvd_of_pow_eq_one 3 h3
      omega
    have hfac : (ζ ^ 3 - 1) * (ζ ^ 6 + ζ ^ 3 + 1) = 0 := by
      linear_combination h9
    have hne : ζ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr h3
    have hzero : ζ ^ 6 + ζ ^ 3 + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
    simpa [g] using hzero
  have hζ_int : IsIntegral ℚ ζ := ⟨g, hg_monic, hζ_root⟩
  haveI : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζ_int
  have hζ_finrank_le : Module.finrank ℚ ℚ⟮ζ⟯ ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hζ_int]
    have hdvd : minpoly ℚ ζ ∣ g := minpoly.dvd ℚ ζ hζ_root
    calc (minpoly ℚ ζ).natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hg_monic.ne_zero
      _ = 6 := hg_natDeg
  let f : Polynomial ℚ := Polynomial.X ^ 9 - Polynomial.C 3
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 3 (by norm_num)
  have hf_irred : Irreducible f := irreducible_X_pow_nine_sub_three
  have hβ_pow9 : (β : ℂ) ^ 9 = 3 := by
    have hβ3 : (β : ℂ) ^ 3 = α := by
      simpa using hβ.symm
    calc (β : ℂ) ^ 9 = ((β : ℂ) ^ 3) ^ 3 := by ring
      _ = α ^ 3 := by rw [hβ3]
      _ = 3 := hα
  have hβ_root : Polynomial.aeval (β : ℂ) f = 0 := by
    simp [f, hβ_pow9]
  have hβ_int : IsIntegral ℚ (β : ℂ) := ⟨f, hf_monic, hβ_root⟩
  have hβ_minpoly : minpoly ℚ (β : ℂ) = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irred hβ_root hf_monic).symm
  have hβ_finrank : Module.finrank ℚ ℚ⟮(β : ℂ)⟯ = 9 := by
    rw [IntermediateField.adjoin.finrank hβ_int, hβ_minpoly]
    exact Polynomial.natDegree_X_pow_sub_C
  have hle : ℚ⟮(β : ℂ)⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.mpr β.2
  have hfinrank_le : Module.finrank ℚ ℚ⟮(β : ℂ)⟯ ≤ Module.finrank ℚ ℚ⟮ζ⟯ :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle).toLinearMap)
      (IntermediateField.inclusion_injective hle)
  omega
