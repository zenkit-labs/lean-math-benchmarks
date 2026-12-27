import Mathlib

open Polynomial

private lemma f_int_irreducible : Irreducible (X ^ 4 - 2 * X ^ 2 - 2 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 4 - 2 * X ^ 2 - 2
  have hf_eq : f = X ^ 4 - (2 * X ^ 2 + 2) := by ring
  have hdeg_tail : (2 * X ^ 2 + 2 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    have h1 : (2 * X ^ 2 : ℤ[X]).degree ≤ 2 := by
      calc (2 * X ^ 2 : ℤ[X]).degree
          ≤ (2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := degree_mul_le _ _
        _ ≤ 0 + 2 := by
            gcongr
            · exact degree_C_le
            · simp
        _ = 2 := by norm_num
    have h2 : (2 : ℤ[X]).degree ≤ 2 := le_trans degree_C_le (by norm_num)
    have h3 : (2 * X ^ 2 + 2 : ℤ[X]).degree ≤ 2 := le_trans (degree_add_le _ _) (max_le h1 h2)
    have h4 : (X ^ 4 : ℤ[X]).degree = 4 := by simp
    rw [h4]
    exact lt_of_le_of_lt h3 (by norm_num)
  have hf_monic : f.Monic := by
    rw [hf_eq]
    exact (monic_X_pow 4).sub_of_left hdeg_tail
  have hf_deg : f.degree = 4 := by
    rw [hf_eq, degree_sub_eq_left_of_degree_lt hdeg_tail]
    simp
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hf_monic.isPrimitive
  · rw [hf_monic.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hf_deg] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [f, coeff_X_pow]
  · rw [hf_deg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [f, coeff_X_pow]
    norm_num

private lemma f_rat_irreducible : Irreducible (X ^ 4 - 2 * X ^ 2 - 2 : ℚ[X]) := by
  have hprim : (X ^ 4 - 2 * X ^ 2 - 2 : ℤ[X]).IsPrimitive := by
    have hf_eq : (X ^ 4 - 2 * X ^ 2 - 2 : ℤ[X]) = X ^ 4 - (2 * X ^ 2 + 2) := by ring
    have hdeg_tail : (2 * X ^ 2 + 2 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
      have h1 : (2 * X ^ 2 : ℤ[X]).degree ≤ 2 := by
        calc (2 * X ^ 2 : ℤ[X]).degree
            ≤ (2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := degree_mul_le _ _
          _ ≤ 0 + 2 := by
              gcongr
              · exact degree_C_le
              · simp
          _ = 2 := by norm_num
      have h2 : (2 : ℤ[X]).degree ≤ 2 := le_trans degree_C_le (by norm_num)
      have h3 : (2 * X ^ 2 + 2 : ℤ[X]).degree ≤ 2 := le_trans (degree_add_le _ _) (max_le h1 h2)
      have h4 : (X ^ 4 : ℤ[X]).degree = 4 := by simp
      rw [h4]
      exact lt_of_le_of_lt h3 (by norm_num)
    rw [hf_eq]
    exact ((monic_X_pow 4).sub_of_left hdeg_tail).isPrimitive
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp f_int_irreducible
  simpa using h

/- The Galois group of the splitting field of $x^4 - 2x^2 - 2$ over $\mathbb{Q}$ is the
dihedral group with eight elements-/
theorem nonempty_galois_mulEquiv_dihedralGroup_four :
    Nonempty (Gal (X ^ 4 - 2 * X ^ 2 - 2 : ℚ[X]) ≃* DihedralGroup 4) := by
  classical
  let p : ℚ[X] := X ^ 4 - 2 * X ^ 2 - 2
  have hp_irr : Irreducible p := f_rat_irreducible
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  haveI : Fact (p.Splits (algebraMap ℚ ℂ)) := Polynomial.Gal.splits_ℚ_ℂ
  have h3_gt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hαr_pos : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.mpr (by linarith)
  have hβr_pos : 0 < Real.sqrt (Real.sqrt 3 - 1) := Real.sqrt_pos.mpr (by linarith)
  let αc : ℂ := ((Real.sqrt (1 + Real.sqrt 3) : ℝ) : ℂ)
  let βc : ℂ := Complex.I * ((Real.sqrt (Real.sqrt 3 - 1) : ℝ) : ℂ)
  have hαc2 : αc ^ 2 = 1 + ((Real.sqrt 3 : ℝ) : ℂ) := by
    dsimp [αc]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hβc2 : βc ^ 2 = 1 - ((Real.sqrt 3 : ℝ) : ℂ) := by
    dsimp [βc]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hsum_c : αc ^ 2 + βc ^ 2 = 2 := by
    rw [hαc2, hβc2]; ring
  have hprod_c : αc ^ 2 * βc ^ 2 = -2 := by
    rw [hαc2, hβc2]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linear_combination -hsq3
  have hmap : p.map (algebraMap ℚ ℂ) =
      (X - C αc) * (X - C (-αc)) * (X - C βc) * (X - C (-βc)) := by
    have hrhs : (X - C αc) * (X - C (-αc)) * (X - C βc) * (X - C (-βc)) =
        X ^ 4 - C (αc ^ 2 + βc ^ 2) * X ^ 2 + C (αc ^ 2 * βc ^ 2) := by
      simp only [map_neg, map_add, map_mul, map_pow]
      ring
    rw [hrhs, hsum_c, hprod_c]
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_X, map_neg, map_ofNat]
    ring
  have hroot_iff_c : ∀ z : ℂ, z ∈ p.rootSet ℂ ↔ z = αc ∨ z = -αc ∨ z = βc ∨ z = -βc := by
    intro z
    rw [mem_rootSet_of_ne hp_ne, aeval_def, eval₂_eq_eval_map, hmap]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    tauto
  have hαc_mem : αc ∈ p.rootSet ℂ := (hroot_iff_c αc).mpr (Or.inl rfl)
  have hβc_mem : βc ∈ p.rootSet ℂ := (hroot_iff_c βc).mpr (Or.inr (Or.inr (Or.inl rfl)))
  let ι : p.SplittingField →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ p.SplittingField ℂ
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  let e : p.rootSet p.SplittingField ≃ p.rootSet ℂ := Gal.rootsEquivRoots p ℂ
  let α : p.SplittingField := (e.symm ⟨αc, hαc_mem⟩).val
  let β : p.SplittingField := (e.symm ⟨βc, hβc_mem⟩).val
  have hια : ι α = αc :=
    congrArg Subtype.val (e.apply_symm_apply ⟨αc, hαc_mem⟩)
  have hιβ : ι β = βc :=
    congrArg Subtype.val (e.apply_symm_apply ⟨βc, hβc_mem⟩)
  have hsumK : α ^ 2 + β ^ 2 = 2 := by
    apply hι_inj
    simp [map_add, map_pow, map_ofNat, hια, hιβ, hsum_c]
  have hα_ne_neg : α ≠ -α := by
    intro h
    have hre := congrArg Complex.re (by simpa [hια, map_neg] using congrArg ι h)
    simp [αc] at hre
    linarith
  have hβ_ne_neg : β ≠ -β := by
    intro h
    have him := congrArg Complex.im (by simpa [hιβ, map_neg] using congrArg ι h)
    simp [βc] at him
    linarith
  have hα_ne_β : α ≠ β := by
    intro h
    have hre := congrArg Complex.re (by simpa [hια, hιβ] using congrArg ι h)
    simp [αc, βc] at hre
    linarith
  have hα_ne_negβ : α ≠ -β := by
    intro h
    have hre := congrArg Complex.re (by simpa [hια, hιβ, map_neg] using congrArg ι h)
    simp [αc, βc] at hre
    linarith
  have hrootsK : ∀ x ∈ p.rootSet p.SplittingField, x = α ∨ x = -α ∨ x = β ∨ x = -β := by
    intro x hx
    have hix : ι x ∈ p.rootSet ℂ := (Gal.mapRoots p ℂ ⟨x, hx⟩).2
    rcases (hroot_iff_c (ι x)).mp hix with h | h | h | h
    · exact Or.inl (hι_inj (by rw [h, hια]))
    · exact Or.inr (Or.inl (hι_inj (by rw [h, map_neg, hια])))
    · exact Or.inr (Or.inr (Or.inl (hι_inj (by rw [h, hιβ]))))
    · exact Or.inr (Or.inr (Or.inr (hι_inj (by rw [h, map_neg, hιβ]))))
  have gal_ext_αβ : ∀ {σ τ : p.Gal}, σ α = τ α → σ β = τ β → σ = τ := by
    intro σ τ h1 h2
    ext x hx
    rcases hrootsK x hx with rfl | rfl | rfl | rfl
    · exact h1
    · simp [map_neg, h1]
    · exact h2
    · simp [map_neg, h2]
  have smul_val : ∀ (σ : p.Gal) (y : p.rootSet ℂ),
      ((σ • y : p.rootSet ℂ) : ℂ) = ι (σ (e.symm y).val) := fun _ _ => rfl
  let s : p.Gal := Gal.restrict p ℂ (Complex.conjAe.restrictScalars ℚ)
  have hsα : s α = α := by
    apply hι_inj
    have h1 := Gal.restrict_smul (Complex.conjAe.restrictScalars ℚ) ⟨αc, hαc_mem⟩
    rw [smul_val] at h1
    rw [h1, hια]
    simp [αc, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]
  have hsβ : s β = -β := by
    apply hι_inj
    have h1 := Gal.restrict_smul (Complex.conjAe.restrictScalars ℚ) ⟨βc, hβc_mem⟩
    rw [smul_val] at h1
    rw [h1, map_neg, hιβ]
    simp [βc, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]
  haveI : MulAction.IsPretransitive p.Gal (p.rootSet ℂ) :=
    Gal.galAction_isPretransitive p ℂ hp_irr
  obtain ⟨ρ, hρ⟩ := MulAction.exists_smul_eq p.Gal
    (⟨αc, hαc_mem⟩ : p.rootSet ℂ) (⟨βc, hβc_mem⟩ : p.rootSet ℂ)
  have hρα : ρ α = β := by
    apply hι_inj
    have h1 := congrArg Subtype.val hρ
    rw [smul_val] at h1
    rw [h1, hιβ]
  have hρβ_sq : (ρ β) ^ 2 = α ^ 2 := by
    have h := congrArg ρ hsumK
    simp only [map_add, map_pow, map_ofNat, hρα] at h
    linear_combination h - hsumK
  have hρβ_cases : ρ β = α ∨ ρ β = -α := sq_eq_sq_iff_eq_or_eq_neg.mp hρβ_sq
  let r : p.Gal := if ρ β = -α then ρ else ρ * s
  have hrα : r α = β := by
    dsimp [r]
    split_ifs
    · exact hρα
    · change ρ (s α) = β
      rw [hsα, hρα]
  have hrβ : r β = -α := by
    dsimp [r]
    split_ifs with h
    · exact h
    · change ρ (s β) = -α
      rw [hsβ, map_neg]
      rcases hρβ_cases with h1 | h1
      · rw [h1]
      · exact absurd h1 h
  have hr2α : (r ^ 2) α = -α := by
    change r (r α) = -α
    rw [hrα, hrβ]
  have hr2β : (r ^ 2) β = -β := by
    change r (r β) = -β
    rw [hrβ, map_neg, hrα]
  have hr3α : (r ^ 3) α = -β := by
    change r ((r ^ 2) α) = -β
    rw [hr2α, map_neg, hrα]
  have hr3β : (r ^ 3) β = α := by
    change r ((r ^ 2) β) = α
    rw [hr2β, map_neg, hrβ, neg_neg]
  have hr4 : r ^ 4 = 1 := by
    apply gal_ext_αβ
    · change r ((r ^ 3) α) = α
      rw [hr3α, map_neg, hrβ, neg_neg]
    · change r ((r ^ 3) β) = β
      rw [hr3β, hrα]
  have hs2 : s * s = 1 := by
    apply gal_ext_αβ
    · change s (s α) = α
      rw [hsα, hsα]
    · change s (s β) = β
      rw [hsβ, map_neg, hsβ, neg_neg]
  have hrs : r * s = s * r ^ 3 := by
    apply gal_ext_αβ
    · change r (s α) = s ((r ^ 3) α)
      rw [hsα, hrα, hr3α, map_neg, hsβ, neg_neg]
    · change r (s β) = s ((r ^ 3) β)
      rw [hsβ, map_neg, hrβ, neg_neg, hr3β, hsα]
  have hr_pow_eq : ∀ k : ℕ, r ^ k = r ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hr4, one_pow, one_mul]
  have hr_pow_mod : ∀ a b : ℕ, a % 4 = b % 4 → r ^ a = r ^ b := by
    intro a b h
    rw [hr_pow_eq a, hr_pow_eq b, h]
  have hr_pow_s : ∀ k : ℕ, r ^ k * s = s * r ^ ((4 - k % 4) % 4) := by
    intro k
    rw [hr_pow_eq k]
    have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 4)
    · simp
    · simpa using hrs
    · show r ^ 2 * s = s * r ^ 2
      calc r ^ 2 * s = r * (r * s) := by rw [sq, mul_assoc]
        _ = r * (s * r ^ 3) := by rw [hrs]
        _ = (r * s) * r ^ 3 := by rw [mul_assoc]
        _ = (s * r ^ 3) * r ^ 3 := by rw [hrs]
        _ = s * r ^ 6 := by rw [mul_assoc, ← pow_add]
        _ = s * r ^ (6 % 4) := by rw [hr_pow_eq 6]
        _ = s * r ^ 2 := by norm_num
    · show r ^ 3 * s = s * r ^ 1
      calc r ^ 3 * s = r * (r * (r * s)) := by rw [pow_succ', sq, mul_assoc, mul_assoc]
        _ = r * (r * (s * r ^ 3)) := by rw [hrs]
        _ = r * ((r * s) * r ^ 3) := by rw [mul_assoc]
        _ = r * ((s * r ^ 3) * r ^ 3) := by rw [hrs]
        _ = (r * s) * r ^ 6 := by rw [mul_assoc, mul_assoc, ← pow_add, ← mul_assoc]
        _ = (s * r ^ 3) * r ^ 6 := by rw [hrs]
        _ = s * r ^ 9 := by rw [mul_assoc, ← pow_add]
        _ = s * r ^ (9 % 4) := by rw [hr_pow_eq 9]
        _ = s * r ^ 1 := by norm_num
  let φ : DihedralGroup 4 →* p.Gal :=
    { toFun := fun g =>
        match g with
        | .r i => r ^ i.val
        | .sr i => s * r ^ i.val
      map_one' := by
        change r ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun x y => by
        rcases x with i | i <;> rcases y with j | j
        · change r ^ (i + j).val = r ^ i.val * r ^ j.val
          rw [← pow_add]
          apply hr_pow_mod
          fin_cases i <;> fin_cases j <;> decide
        · change s * r ^ (j - i).val = r ^ i.val * (s * r ^ j.val)
          rw [← mul_assoc, hr_pow_s i.val, mul_assoc, ← pow_add]
          congr 1
          apply hr_pow_mod
          fin_cases i <;> fin_cases j <;> decide
        · change s * r ^ (i + j).val = (s * r ^ i.val) * r ^ j.val
          rw [mul_assoc, ← pow_add]
          congr 1
          apply hr_pow_mod
          fin_cases i <;> fin_cases j <;> decide
        · change r ^ (j - i).val = (s * r ^ i.val) * (s * r ^ j.val)
          calc r ^ (j - i).val
              = r ^ ((4 - i.val % 4) % 4 + j.val) := by
                  apply hr_pow_mod
                  fin_cases i <;> fin_cases j <;> decide
            _ = (s * s) * (r ^ ((4 - i.val % 4) % 4) * r ^ j.val) := by
                  rw [hs2, one_mul, pow_add]
            _ = s * (s * r ^ ((4 - i.val % 4) % 4)) * r ^ j.val := by group
            _ = s * (r ^ i.val * s) * r ^ j.val := by rw [← hr_pow_s i.val]
            _ = (s * r ^ i.val) * (s * r ^ j.val) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hα : φ g α = α := by rw [hg]; rfl
    have hβ : φ g β = β := by rw [hg]; rfl
    rcases g with i | i <;> fin_cases i
    · rfl
    · change (r ^ 1) α = α at hα
      rw [pow_one, hrα] at hα
      exact absurd hα.symm hα_ne_β
    · change (r ^ 2) α = α at hα
      rw [hr2α] at hα
      exact absurd hα.symm hα_ne_neg
    · change (r ^ 3) α = α at hα
      rw [hr3α] at hα
      exact absurd hα.symm hα_ne_negβ
    · change s ((r ^ 0) β) = β at hβ
      rw [pow_zero] at hβ
      change s β = β at hβ
      rw [hsβ] at hβ
      exact absurd hβ.symm hβ_ne_neg
    · change s ((r ^ 1) α) = α at hα
      rw [pow_one, hrα, hsβ] at hα
      exact absurd hα.symm hα_ne_negβ
    · change s ((r ^ 2) α) = α at hα
      rw [hr2α, map_neg, hsα] at hα
      exact absurd hα.symm hα_ne_neg
    · change s ((r ^ 3) α) = α at hα
      rw [hr3α, map_neg, hsβ, neg_neg] at hα
      exact absurd hα.symm hα_ne_β
  have hφ_surj : Function.Surjective φ := by
    intro σ
    have hσα_mem : σ α ∈ p.rootSet p.SplittingField :=
      (Gal.galActionAux (p := p)).smul σ (e.symm ⟨αc, hαc_mem⟩) |>.2
    have hsq : (σ α) ^ 2 + (σ β) ^ 2 = 2 := by
      have h := congrArg σ hsumK
      simpa [map_add, map_pow, map_ofNat] using h
    rcases hrootsK (σ α) hσα_mem with h1 | h1 | h1 | h1
    · have h2 : (σ β) ^ 2 = β ^ 2 := by
        have h1sq : (σ α) ^ 2 = α ^ 2 := by rw [h1]
        linear_combination hsq - hsumK - h1sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · refine ⟨.r 0, gal_ext_αβ ?_ ?_⟩
        · change (r ^ 0) α = σ α; rw [pow_zero, h1]; rfl
        · change (r ^ 0) β = σ β; rw [pow_zero, h3]; rfl
      · refine ⟨.sr 0, gal_ext_αβ ?_ ?_⟩
        · change s ((r ^ 0) α) = σ α; rw [pow_zero]; change s α = σ α; rw [hsα, h1]
        · change s ((r ^ 0) β) = σ β; rw [pow_zero]; change s β = σ β; rw [hsβ, h3]
    · have h2 : (σ β) ^ 2 = β ^ 2 := by
        have h1sq : (σ α) ^ 2 = α ^ 2 := by rw [h1]; ring
        linear_combination hsq - hsumK - h1sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · refine ⟨.sr 2, gal_ext_αβ ?_ ?_⟩
        · change s ((r ^ 2) α) = σ α; rw [hr2α, map_neg, hsα, h1]
        · change s ((r ^ 2) β) = σ β; rw [hr2β, map_neg, hsβ, neg_neg, h3]
      · refine ⟨.r 2, gal_ext_αβ ?_ ?_⟩
        · change (r ^ 2) α = σ α; rw [hr2α, h1]
        · change (r ^ 2) β = σ β; rw [hr2β, h3]
    · have h2 : (σ β) ^ 2 = α ^ 2 := by
        have h1sq : (σ α) ^ 2 = β ^ 2 := by rw [h1]
        linear_combination hsq - hsumK - h1sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · refine ⟨.sr 3, gal_ext_αβ ?_ ?_⟩
        · change s ((r ^ 3) α) = σ α; rw [hr3α, map_neg, hsβ, neg_neg, h1]
        · change s ((r ^ 3) β) = σ β; rw [hr3β, hsα, h3]
      · refine ⟨.r 1, gal_ext_αβ ?_ ?_⟩
        · change (r ^ 1) α = σ α; rw [pow_one, hrα, h1]
        · change (r ^ 1) β = σ β; rw [pow_one, hrβ, h3]
    · have h2 : (σ β) ^ 2 = α ^ 2 := by
        have h1sq : (σ α) ^ 2 = β ^ 2 := by rw [h1]; ring
        linear_combination hsq - hsumK - h1sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · refine ⟨.r 3, gal_ext_αβ ?_ ?_⟩
        · change (r ^ 3) α = σ α; rw [hr3α, h1]
        · change (r ^ 3) β = σ β; rw [hr3β, h3]
      · refine ⟨.sr 1, gal_ext_αβ ?_ ?_⟩
        · change s ((r ^ 1) α) = σ α; rw [pow_one, hrα, hsβ, h1]
        · change s ((r ^ 1) β) = σ β; rw [pow_one, hrβ, map_neg, hsα, h3]
  exact ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩
