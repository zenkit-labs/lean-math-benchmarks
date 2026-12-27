import Mathlib

open Polynomial
/--Let \( f \in \mathbb{Q}[X] \) and \( \xi \in \mathbb{C} \) be a root of unity. Show that \( f(\xi) \neq 2^{\frac{1}{4}} \).-/
theorem eval₂_algebraMap_ne_two_pow_one_dvd_four {n : ℕ} (hn : 1 ≤ n) (f : ℚ[X]) (ξ : ℂˣ)
    (h : ξ ∈ rootsOfUnity n ℂ) : f.eval₂ (algebraMap ℚ ℂ) ξ ≠ (2 : ℂ) ^ ((1 : ℂ) / 4) := by
  intro hα
  set α : ℂ := (2 : ℂ) ^ ((1 : ℂ) / 4)
  -- Properties of α = 2^(1/4)
  have hα_real : α = (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  have hα_conj : starRingEnd ℂ α = α := by
    rw [hα_real, Complex.conj_ofReal]
  have hα_pow : α ^ 4 = 2 := by
    have hmul := Complex.cpow_nat_mul (2 : ℂ) 4 ((1 : ℂ) / 4)
    have h4 : ((4 : ℕ) : ℂ) * ((1 : ℂ) / 4) = 1 := by norm_num
    rw [h4, Complex.cpow_one] at hmul
    exact hmul.symm
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hα_pow
    norm_num at hα_pow
  -- Properties of ξ
  have hξn : (ξ : ℂ) ^ n = 1 := (mem_rootsOfUnity' n ξ).mp h
  set d : ℕ := orderOf (ξ : ℂ)
  have hd_fin : IsOfFinOrder (ξ : ℂ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hξn⟩
  have hd_pos : 0 < d := orderOf_pos_iff.mpr hd_fin
  haveI : NeZero d := ⟨hd_pos.ne'⟩
  have hprim : IsPrimitiveRoot (ξ : ℂ) d := IsPrimitiveRoot.orderOf (ξ : ℂ)
  have hξd : (ξ : ℂ) ^ d = 1 := pow_orderOf_eq_one (ξ : ℂ)
  have hξ_norm : ‖(ξ : ℂ)‖ = 1 := by
    have hnorm_pow : ‖(ξ : ℂ)‖ ^ d = 1 := by rw [← norm_pow, hξd, norm_one]
    rcases lt_trichotomy ‖(ξ : ℂ)‖ 1 with hlt | heq | hgt
    · exact absurd hnorm_pow (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hd_pos.ne'))
    · exact heq
    · exact absurd hnorm_pow (ne_of_gt (one_lt_pow₀ hgt hd_pos.ne'))
  have hξ_conj : starRingEnd ℂ (ξ : ℂ) = (ξ : ℂ) ^ (d - 1) := by
    have h1 : starRingEnd ℂ (ξ : ℂ) * (ξ : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ_norm]
      norm_num
    have h2 : (ξ : ℂ) ^ (d - 1) * (ξ : ℂ) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos, hξd]
    exact mul_right_cancel₀ (Units.ne_zero ξ) (h1.trans h2.symm)
  -- Conjugation of f(ξ) = α gives f(ξ^(d-1)) = α
  have hconj_rat : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by
    ext q
    simp
  have hα_inv : f.eval₂ (algebraMap ℚ ℂ) ((ξ : ℂ) ^ (d - 1)) = α := by
    calc
      f.eval₂ (algebraMap ℚ ℂ) ((ξ : ℂ) ^ (d - 1))
          = f.eval₂ ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (starRingEnd ℂ (ξ : ℂ)) := by
            rw [hξ_conj, hconj_rat]
      _ = starRingEnd ℂ (f.eval₂ (algebraMap ℚ ℂ) (ξ : ℂ)) :=
            (Polynomial.hom_eval₂ f (algebraMap ℚ ℂ) (starRingEnd ℂ) (ξ : ℂ)).symm
      _ = starRingEnd ℂ α := by rw [hα]
      _ = α := hα_conj
  -- Minimal polynomial of α over ℚ is X^4 - 2
  let Pℤ : ℤ[X] := X ^ 4 - C 2
  have hPℤ_monic : Pℤ.Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hPℤ_deg : Pℤ.degree = 4 := degree_X_pow_sub_C (by norm_num) 2
  have hPℤ_irred : Irreducible Pℤ := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    · rw [hPℤ_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro k hk
      rw [hPℤ_deg] at hk
      have hk4 : k < 4 := WithBot.coe_lt_coe.mp hk
      rw [Ideal.mem_span_singleton]
      interval_cases k <;> simp [Pℤ, coeff_X_pow, coeff_C]
    · rw [hPℤ_deg]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [Pℤ]
      norm_num
    · exact hPℤ_monic.isPrimitive
  let Pℚ : ℚ[X] := X ^ 4 - C 2
  have hP_map : Pℤ.map (Int.castRingHom ℚ) = Pℚ := by
    change (X ^ 4 - C (2 : ℤ)).map (Int.castRingHom ℚ) = X ^ 4 - C (2 : ℚ)
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hPℚ_irred : Irreducible Pℚ := by
    rw [← hP_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hPℤ_monic.isPrimitive).mp hPℤ_irred
  have hPℚ_monic : Pℚ.Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hPℚ_aeval : aeval α Pℚ = 0 := by simp [Pℚ, hα_pow]
  have hα_int : IsIntegral ℚ α := ⟨Pℚ, hPℚ_monic, hPℚ_aeval⟩
  have hmin : minpoly ℚ α = Pℚ :=
    (minpoly.eq_of_irreducible_of_monic hPℚ_irred hPℚ_aeval hPℚ_monic).symm
  -- Lift embedding ψ : ℚ⟮α⟯ →ₐ[ℚ] ℂ (α ↦ I * α) to φ : ℚ⟮ξ⟯ →ₐ[ℚ] ℂ
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α}
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(ξ : ℂ)}
  let ξE : E := IntermediateField.AdjoinSimple.gen ℚ (ξ : ℂ)
  have hcoe_aeval : ∀ x : E, ((aeval x f : E) : ℂ) = f.eval₂ (algebraMap ℚ ℂ) (x : ℂ) := by
    intro x
    change E.val (aeval x f) = f.eval₂ (algebraMap ℚ ℂ) (E.val x)
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
  have hα_mem_E : α ∈ E := by
    have hcoe : ((aeval ξE f : E) : ℂ) = α := by
      rw [hcoe_aeval]
      simpa [ξE, IntermediateField.AdjoinSimple.coe_gen] using hα
    rw [← hcoe]
    exact (aeval ξE f).2
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr (by simp [hα_mem_E])
  letI : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  haveI : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have hξ_int : IsIntegral ℚ (ξ : ℂ) :=
    ⟨X ^ n - C 1, monic_X_pow_sub_C 1 (by omega), by simp [hξn]⟩
  haveI : Algebra.IsAlgebraic ℚ E := IntermediateField.isAlgebraic_adjoin_simple hξ_int
  haveI : Algebra.IsAlgebraic L E :=
    ⟨fun x => ((Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top).isAlgebraic⟩
  have hIα_root : Complex.I * α ∈ (minpoly ℚ α).aroots ℂ := by
    rw [hmin, mem_aroots]
    refine ⟨hPℚ_monic.ne_zero, ?_⟩
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
    simp [Pℚ, mul_pow, hI4, hα_pow]
  let ψ : L →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hα_int).symm ⟨Complex.I * α, hIα_root⟩
  have hψ_gen : ψ (IntermediateField.AdjoinSimple.gen ℚ α) = Complex.I * α :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hα_int ⟨Complex.I * α, hIα_root⟩
  obtain ⟨φ, hφ⟩ :=
    IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (K := ℚ) (L := L) (E := E) (M := ℂ) ψ
  dsimp only at hφ
  have hφα : φ ⟨α, hα_mem_E⟩ = Complex.I * α := by
    have h1 : algebraMap L E (IntermediateField.AdjoinSimple.gen ℚ α) = ⟨α, hα_mem_E⟩ :=
      Subtype.ext rfl
    rw [← h1]
    have h2 : φ (algebraMap L E (IntermediateField.AdjoinSimple.gen ℚ α)) =
        φ.restrictDomain L (IntermediateField.AdjoinSimple.gen ℚ α) := rfl
    rw [h2, hφ, hψ_gen]
  -- Compare φ(f(ξ)) and φ(f(ξ^(d-1)))
  let ζ : ℂ := φ ξE
  have hζd : ζ ^ d = 1 := by
    rw [← map_pow]
    have hξEd : ξE ^ d = 1 := Subtype.ext (by simpa [ξE] using hξd)
    rw [hξEd, map_one]
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one hζd
  have hζ_conj : starRingEnd ℂ ζ = ζ ^ (d - 1) := by
    rw [← hk, map_pow, hξ_conj, ← pow_mul, mul_comm, pow_mul]
  have hαE1 : (⟨α, hα_mem_E⟩ : E) = aeval ξE f := by
    apply Subtype.ext
    rw [hcoe_aeval]
    simpa [ξE, IntermediateField.AdjoinSimple.coe_gen] using hα.symm
  have hαE2 : (⟨α, hα_mem_E⟩ : E) = aeval (ξE ^ (d - 1)) f := by
    apply Subtype.ext
    rw [hcoe_aeval]
    simpa [ξE, IntermediateField.AdjoinSimple.coe_gen] using hα_inv.symm
  have hval1 : f.eval₂ (algebraMap ℚ ℂ) ζ = Complex.I * α := by
    have h1 := congr_arg φ hαE1
    rw [hφα, ← Polynomial.aeval_algHom_apply] at h1
    simpa [Polynomial.aeval_def, ζ] using h1.symm
  have hval2 : f.eval₂ (algebraMap ℚ ℂ) (ζ ^ (d - 1)) = Complex.I * α := by
    have h1 := congr_arg φ hαE2
    rw [hφα, ← Polynomial.aeval_algHom_apply, map_pow] at h1
    simpa [Polynomial.aeval_def, ζ] using h1.symm
  have hcontra : Complex.I * α = -(Complex.I * α) := by
    calc
      Complex.I * α = f.eval₂ (algebraMap ℚ ℂ) (ζ ^ (d - 1)) := hval2.symm
      _ = f.eval₂ ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (starRingEnd ℂ ζ) := by
            rw [hζ_conj, hconj_rat]
      _ = starRingEnd ℂ (f.eval₂ (algebraMap ℚ ℂ) ζ) :=
            (Polynomial.hom_eval₂ f (algebraMap ℚ ℂ) (starRingEnd ℂ) ζ).symm
      _ = starRingEnd ℂ (Complex.I * α) := by rw [hval1]
      _ = -(Complex.I * α) := by rw [map_mul, Complex.conj_I, hα_conj, neg_mul]
  have hzero : 2 * (Complex.I * α) = 0 := by linear_combination hcontra
  have hne : 2 * (Complex.I * α) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hα_ne)
  exact hne hzero
