import Mathlib

open Polynomial IntermediateField

private lemma prod_fst_pow {A B : Type*} [Monoid A] [Monoid B] (x : A × B) (n : ℕ) :
    (x ^ n).1 = x.1 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Prod.fst_mul, ih]

private lemma prod_snd_pow {A B : Type*} [Monoid A] [Monoid B] (x : A × B) (n : ℕ) :
    (x ^ n).2 = x.2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Prod.snd_mul, ih]

private lemma deg2_repr (g : ℚ[X]) (hg : g.natDegree = 2) :
    (∀ x : AdjoinRoot g, ∃ p q : ℚ,
      x = algebraMap ℚ (AdjoinRoot g) p + algebraMap ℚ (AdjoinRoot g) q * AdjoinRoot.root g) ∧
    (∀ p q : ℚ,
      algebraMap ℚ (AdjoinRoot g) p + algebraMap ℚ (AdjoinRoot g) q * AdjoinRoot.root g = 0 →
      p = 0 ∧ q = 0) := by
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hg; omega
  constructor
  · intro x
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    let r := h % g
    have hmk : AdjoinRoot.mk g h = AdjoinRoot.mk g r := by
      rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
      have hdiv := EuclideanDomain.div_add_mod h g
      exact ⟨h / g, (eq_sub_of_add_eq hdiv).symm⟩
    have hr_deg : ∀ k ≥ 2, r.coeff k = 0 := by
      intro k hk
      by_cases hr0 : r = 0
      · rw [hr0, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        have hlt : r.degree < g.degree := EuclideanDomain.mod_lt h hg_ne
        have hlt' : r.natDegree < g.natDegree := (natDegree_lt_natDegree_iff hr0).mpr hlt
        omega
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [hr_deg (k + 2) (by omega), coeff_X]
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    conv_lhs => rw [hmk, hr_eq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  · intro p q hpq
    have hmk : AdjoinRoot.mk g (C p + C q * X) = 0 := by
      simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using hpq
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hzero : C p + C q * X = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hmk hne
      have hle1 : (C p + C q * X).natDegree ≤ 1 := by
        refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [natDegree_C]; omega
        · have hmul : (C q * X).natDegree ≤ (C q).natDegree + X.natDegree := natDegree_mul_le
          rw [natDegree_C, natDegree_X] at hmul
          omega
      omega
    have h0 := congrArg (fun u : ℚ[X] => u.coeff 0) hzero
    have h1 := congrArg (fun u : ℚ[X] => u.coeff 1) hzero
    simp [coeff_C, coeff_X] at h0 h1
    exact ⟨h0, h1⟩

private lemma deg4_natDegree (c : ℚ) : (X ^ 4 - C c : ℚ[X]).natDegree = 4 := by
  have hlt : (C c : ℚ[X]).natDegree < (X ^ 4 : ℚ[X]).natDegree := by
    rw [natDegree_C, natDegree_X_pow]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma deg4_monic (c : ℚ) : (X ^ 4 - C c : ℚ[X]).Monic := by
  have hlt : (C c : ℚ[X]).degree < (X ^ 4 : ℚ[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  exact (monic_X_pow 4).sub_of_left hlt

private lemma deg4_repr (c : ℚ) (x : AdjoinRoot (X ^ 4 - C c : ℚ[X])) :
    ∃ c₀ c₁ c₂ c₃ : ℚ,
      x = algebraMap ℚ (AdjoinRoot (X ^ 4 - C c : ℚ[X])) c₀ +
          algebraMap ℚ (AdjoinRoot (X ^ 4 - C c : ℚ[X])) c₁ * AdjoinRoot.root _ +
          algebraMap ℚ (AdjoinRoot (X ^ 4 - C c : ℚ[X])) c₂ * AdjoinRoot.root _ ^ 2 +
          algebraMap ℚ (AdjoinRoot (X ^ 4 - C c : ℚ[X])) c₃ * AdjoinRoot.root _ ^ 3 := by
  let f : ℚ[X] := X ^ 4 - C c
  have hf_deg : f.natDegree = 4 := deg4_natDegree c
  have hf_ne : f ≠ 0 := (deg4_monic c).ne_zero
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
  let r := h % f
  have hmk : AdjoinRoot.mk f h = AdjoinRoot.mk f r := by
    rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
    have hdiv := EuclideanDomain.div_add_mod h f
    exact ⟨h / f, (eq_sub_of_add_eq hdiv).symm⟩
  have hr_deg : ∀ k ≥ 4, r.coeff k = 0 := by
    intro k hk
    by_cases hr0 : r = 0
    · rw [hr0, coeff_zero]
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt : r.degree < f.degree := EuclideanDomain.mod_lt h hf_ne
      have hlt' : r.natDegree < f.natDegree := (natDegree_lt_natDegree_iff hr0).mpr hlt
      omega
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 + C (r.coeff 3) * X ^ 3 := by
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · simp [hr_deg (k + 4) (by omega), coeff_X]
  refine ⟨r.coeff 0, r.coeff 1, r.coeff 2, r.coeff 3, ?_⟩
  conv_lhs => rw [hmk, hr_eq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

private lemma branch1_irred {c : ℚ} (hc : c ≠ 0) (hirr : Irreducible (X ^ 4 - C c : ℚ[X]))
    (σ : AdjoinRoot (X ^ 4 - C c : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C c : ℚ[X])) :
    σ ^ 2 = 1 := by
  let f : ℚ[X] := X ^ 4 - C c
  have hf_deg : f.natDegree = 4 := deg4_natDegree c
  have hf_ne : f ≠ 0 := (deg4_monic c).ne_zero
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  have hfin : Module.finrank ℚ (AdjoinRoot f) = 4 := by
    rw [(AdjoinRoot.powerBasis hf_ne).finrank]
    exact hf_deg
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hα4 : α ^ 4 = algebraMap ℚ (AdjoinRoot f) c := by
    have h0 : Polynomial.aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [f, map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hα4
    exact hc ((algebraMap ℚ (AdjoinRoot f)).injective (by rw [map_zero]; exact hα4.symm))
  suffices hsqα : σ (σ α) = α by
    apply AlgEquiv.ext
    have hhom : ((σ ^ 2 : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f) : AdjoinRoot f →ₐ[ℚ] AdjoinRoot f) =
        AlgHom.id ℚ (AdjoinRoot f) := by
      apply AdjoinRoot.algHom_ext
      change (σ ^ 2) α = α
      rw [sq, AlgEquiv.mul_apply, hsqα]
    intro x
    exact AlgHom.congr_fun hhom x
  let ζ : AdjoinRoot f := σ α / α
  have hσα : σ α = ζ * α := (div_mul_cancel₀ (σ α) hα0).symm
  have hζ4 : ζ ^ 4 = 1 := by
    have h1 : σ α ^ 4 = α ^ 4 := by
      rw [← map_pow, hα4, AlgEquiv.commutes]
    rw [hσα, mul_pow] at h1
    have hα4_ne : α ^ 4 ≠ 0 := pow_ne_zero 4 hα0
    exact mul_right_cancel₀ hα4_ne (by rw [one_mul]; exact h1)
  have hζ2_cases : ζ ^ 2 = 1 ∨ ζ ^ 2 = -1 := by
    have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ4
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hζ2_cases with hζ2 | hζ2
  · have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hζ1 : ζ = 1 := sub_eq_zero.mp h1
      rw [hζ1, one_mul] at hσα
      rw [hσα, hσα]
    · have hζn1 : ζ = -1 := eq_neg_of_add_eq_zero_left h2
      rw [hζn1, neg_one_mul] at hσα
      rw [hσα, map_neg, hσα, neg_neg]
  · have hσζ2 : σ ζ ^ 2 = ζ ^ 2 := by
      rw [← map_pow, hζ2, map_neg, map_one]
    have hσζ_cases : σ ζ = -ζ ∨ σ ζ = ζ := by
      have hfac : (σ ζ + ζ) * (σ ζ - ζ) = 0 := by linear_combination hσζ2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (eq_neg_of_add_eq_zero_left h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    rcases hσζ_cases with hσζ | hσζ
    · rw [hσα, map_mul, hσζ, hσα]
      linear_combination -(α) * hζ2
    · have hσα2 : σ (α ^ 2) = -(α ^ 2) := by
        rw [map_pow, hσα, mul_pow, hζ2, neg_one_mul]
      have hlin_pair : ∀ r s : ℚ, algebraMap ℚ (AdjoinRoot f) r + algebraMap ℚ (AdjoinRoot f) s * ζ = 0 →
          r = 0 ∧ s = 0 := by
        intro r s hrs
        by_cases hs : s = 0
        · subst hs
          simp only [map_zero, zero_mul, add_zero] at hrs
          exact ⟨(algebraMap ℚ (AdjoinRoot f)).injective (by rw [map_zero]; exact hrs), rfl⟩
        · exfalso
          have hsK : algebraMap ℚ (AdjoinRoot f) s ≠ 0 :=
            (map_ne_zero (algebraMap ℚ (AdjoinRoot f))).mpr hs
          have hζ_eq : ζ = algebraMap ℚ (AdjoinRoot f) (-r / s) := by
            rw [map_div₀, map_neg]
            exact eq_div_of_mul_eq hsK (by linear_combination hrs)
          have hsq := hζ2
          rw [hζ_eq, ← map_pow] at hsq
          have hq : (-r / s) ^ 2 = -1 :=
            (algebraMap ℚ (AdjoinRoot f)).injective (by rw [map_neg, map_one]; exact hsq)
          nlinarith [sq_nonneg (-r / s)]
      let v : Fin 4 → AdjoinRoot f := ![1, ζ, α ^ 2, ζ * α ^ 2]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = ζ := rfl
      have hv2 : v 2 = α ^ 2 := rfl
      have hv3 : v 3 = ζ * α ^ 2 := rfl
      have hv_li : LinearIndependent ℚ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3] at hg
        simp only [Algebra.smul_def, mul_one] at hg
        have hσc : ∀ q : ℚ, σ (algebraMap ℚ (AdjoinRoot f) q) = algebraMap ℚ (AdjoinRoot f) q :=
          fun q => σ.commutes q
        have hσg := congrArg σ hg
        simp only [map_add, map_mul, map_zero, hσc, hσζ, hσα2, mul_neg] at hσg
        have htwo : (2 : AdjoinRoot f) ≠ 0 := by norm_num
        have hpart1 : algebraMap ℚ (AdjoinRoot f) (g 0) + algebraMap ℚ (AdjoinRoot f) (g 1) * ζ = 0 := by
          have hsum : (2 : AdjoinRoot f) * (algebraMap ℚ (AdjoinRoot f) (g 0) + algebraMap ℚ (AdjoinRoot f) (g 1) * ζ) = 0 := by
            linear_combination hg + hσg
          exact (mul_eq_zero.mp hsum).resolve_left htwo
        have hpart2 : algebraMap ℚ (AdjoinRoot f) (g 2) + algebraMap ℚ (AdjoinRoot f) (g 3) * ζ = 0 := by
          have hdiff : (2 * α ^ 2) * (algebraMap ℚ (AdjoinRoot f) (g 2) + algebraMap ℚ (AdjoinRoot f) (g 3) * ζ) = 0 := by
            linear_combination hg - hσg
          exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero htwo (pow_ne_zero 2 hα0))
        have h01 := hlin_pair (g 0) (g 1) hpart1
        have h23 := hlin_pair (g 2) (g 3) hpart2
        intro i
        fin_cases i
        · exact h01.1
        · exact h01.2
        · exact h23.1
        · exact h23.2
      let b := basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hfin])
      have hσ2_eq : ((σ * σ).toLinearEquiv : AdjoinRoot f →ₗ[ℚ] AdjoinRoot f) = LinearMap.id := by
        apply b.ext
        intro i
        have hbi : b i = v i := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
        rw [hbi]
        fin_cases i
        · change σ (σ (v 0)) = v 0
          rw [hv0, map_one, map_one]
        · change σ (σ (v 1)) = v 1
          rw [hv1, hσζ, hσζ]
        · change σ (σ (v 2)) = v 2
          rw [hv2, hσα2, map_neg, hσα2, neg_neg]
        · change σ (σ (v 3)) = v 3
          rw [hv3, map_mul, hσζ, hσα2, mul_neg, map_neg, map_mul, hσζ, hσα2, mul_neg, neg_neg]
      exact LinearMap.congr_fun hσ2_eq α

private lemma reducible_dichotomy {c : ℚ} (hc : c ≠ 0) (hirr : ¬ Irreducible (X ^ 4 - C c : ℚ[X])) :
    (∃ v : ℚ, 0 < v ∧ c = v ^ 2) ∨ (∃ k : ℚ, k ≠ 0 ∧ c = -4 * k ^ 4) := by
  let f : ℚ[X] := X ^ 4 - C c
  have hf_deg : f.natDegree = 4 := deg4_natDegree c
  have hf_monic : f.Monic := deg4_monic c
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hirr
  push_neg at hirr
  obtain ⟨p, q, hpq, hp_nu, hq_nu⟩ := hirr hf_not_unit
  have hp_ne : p ≠ 0 := fun h0 => hf_ne (by change X ^ 4 - C c = 0; rw [hpq, h0, zero_mul])
  have hq_ne : q ≠ 0 := fun h0 => hf_ne (by change X ^ 4 - C c = 0; rw [hpq, h0, mul_zero])
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    apply hp_nu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 => hp_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero])))
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    apply hq_nu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 => hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero])))
  have hdeg_sum : p.natDegree + q.natDegree = 4 := by
    rw [← natDegree_mul hp_ne hq_ne, ← hpq, hf_deg]
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hpq]
    exact hf_monic.leadingCoeff
  have hp_lc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
  let p' := C p.leadingCoeff⁻¹ * p
  let q' := C q.leadingCoeff⁻¹ * q
  have hp'q' : f = p' * q' := by
    simp only [p', q']
    have h1 : p.leadingCoeff⁻¹ * q.leadingCoeff⁻¹ = 1 := by
      rw [← mul_inv, hlc_mul, inv_one]
    calc f = p * q := hpq
      _ = C (p.leadingCoeff⁻¹ * q.leadingCoeff⁻¹) * (p * q) := by rw [h1, map_one, one_mul]
      _ = (C p.leadingCoeff⁻¹ * p) * (C q.leadingCoeff⁻¹ * q) := by rw [map_mul]; ring
  have hp'_deg : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero hp_lc)
  have hq'_deg : q'.natDegree = q.natDegree := natDegree_C_mul (inv_ne_zero hq_lc)
  have hp'_monic : p'.Monic := by
    rw [Monic, leadingCoeff, hp'_deg, coeff_C_mul]
    exact inv_mul_cancel₀ hp_lc
  have hq'_monic : q'.Monic := by
    rw [Monic, leadingCoeff, hq'_deg, coeff_C_mul]
    exact inv_mul_cancel₀ hq_lc
  have hdeg1_case : ∀ r s : ℚ[X], f = r * s → r.Monic → r.natDegree = 1 →
      ∃ v : ℚ, 0 < v ∧ c = v ^ 2 := by
    intro r s hrs hr_mon hr_deg
    have hr1 : r.coeff 1 = 1 := by rw [← hr_deg]; exact hr_mon.coeff_natDegree
    have hr_eq : r = X + C (r.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp [hr1]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 2), coeff_X]
    set r0 := r.coeff 0
    have hev := congrArg (eval (-r0)) hrs
    rw [hr_eq] at hev
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_add, neg_add_cancel, zero_mul] at hev
    have hc_eq : c = ((-r0) ^ 2) ^ 2 := by linear_combination -hev
    have hpos : 0 < (-r0) ^ 2 := by
      rcases lt_or_eq_of_le (sq_nonneg (-r0)) with hlt | h0
      · exact hlt
      · exfalso; rw [← h0, zero_pow (by norm_num : 2 ≠ 0)] at hc_eq; exact hc hc_eq
    exact ⟨(-r0) ^ 2, hpos, hc_eq⟩
  by_cases h1 : p'.natDegree = 1
  · exact Or.inl (hdeg1_case p' q' hp'q' hp'_monic h1)
  · by_cases h3 : q'.natDegree = 1
    · exact Or.inl (hdeg1_case q' p' (by rw [mul_comm, hp'q']) hq'_monic h3)
    · have hp2 : p'.natDegree = 2 := by omega
      have hq2 : q'.natDegree = 2 := by omega
      let u₁ := p'.coeff 1
      let v₁ := p'.coeff 0
      let u₂ := q'.coeff 1
      let v₂ := q'.coeff 0
      have hp2c : p'.coeff 2 = 1 := by rw [← hp2]; exact hp'_monic.coeff_natDegree
      have hq2c : q'.coeff 2 = 1 := by rw [← hq2]; exact hq'_monic.coeff_natDegree
      have hp'_eq : p' = X ^ 2 + C u₁ * X + C v₁ := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [v₁]
        · simp [u₁]
        · simp [hp2c]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : p'.natDegree < k + 3), coeff_X]
      have hq'_eq : q' = X ^ 2 + C u₂ * X + C v₂ := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [v₂]
        · simp [u₂]
        · simp [hq2c]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : q'.natDegree < k + 3), coeff_X]
      have hexp : X ^ 4 - C c = X ^ 4 + C (u₁ + u₂) * X ^ 3 + C (v₁ + v₂ + u₁ * u₂) * X ^ 2 +
          C (u₁ * v₂ + u₂ * v₁) * X + C (v₁ * v₂) := by
        calc X ^ 4 - C c = p' * q' := hp'q'
          _ = (X ^ 2 + C u₁ * X + C v₁) * (X ^ 2 + C u₂ * X + C v₂) := by rw [hp'_eq, hq'_eq]
          _ = X ^ 4 + C (u₁ + u₂) * X ^ 3 + C (v₁ + v₂ + u₁ * u₂) * X ^ 2 +
              C (u₁ * v₂ + u₂ * v₁) * X + C (v₁ * v₂) := by
            simp only [map_add, map_mul]; ring
      have hc3 := congrArg (fun g : ℚ[X] => g.coeff 3) hexp
      have hc2 := congrArg (fun g : ℚ[X] => g.coeff 2) hexp
      have hc1 := congrArg (fun g : ℚ[X] => g.coeff 1) hexp
      have hc0 := congrArg (fun g : ℚ[X] => g.coeff 0) hexp
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X,
        eq_self_iff_true,
        eq_false (by decide : (3 : ℕ) ≠ 4), eq_false (by decide : (3 : ℕ) ≠ 2),
        eq_false (by decide : (3 : ℕ) ≠ 1), eq_false (by decide : (3 : ℕ) ≠ 0),
        eq_false (by decide : (2 : ℕ) ≠ 4), eq_false (by decide : (2 : ℕ) ≠ 3),
        eq_false (by decide : (2 : ℕ) ≠ 1), eq_false (by decide : (2 : ℕ) ≠ 0),
        eq_false (by decide : (1 : ℕ) ≠ 4), eq_false (by decide : (1 : ℕ) ≠ 3),
        eq_false (by decide : (1 : ℕ) ≠ 2), eq_false (by decide : (1 : ℕ) ≠ 0),
        eq_false (by decide : (0 : ℕ) ≠ 4), eq_false (by decide : (0 : ℕ) ≠ 3),
        eq_false (by decide : (0 : ℕ) ≠ 2), eq_false (by decide : (0 : ℕ) ≠ 1),
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at hc3 hc2 hc1 hc0
      by_cases hu1 : u₁ = 0
      · have hu2 : u₂ = 0 := by linarith
        have hv2 : v₂ = -v₁ := by rw [hu1, hu2] at hc2; linarith
        have hc_eq : c = |v₁| ^ 2 := by
          rw [sq_abs]
          rw [hv2] at hc0
          linear_combination -hc0
        have hpos : 0 < |v₁| := by
          rw [abs_pos]
          intro hv0
          rw [hv0, abs_zero, zero_pow (by norm_num : 2 ≠ 0)] at hc_eq
          exact hc hc_eq
        exact Or.inl ⟨|v₁|, hpos, hc_eq⟩
      · have hu2 : u₂ = -u₁ := by linarith
        have hv12 : v₁ = v₂ := by
          have hprod : u₁ * (v₂ - v₁) = 0 := by rw [hu2] at hc1; linear_combination -hc1
          have := (mul_eq_zero.mp hprod).resolve_left hu1
          linarith
        have hv1 : v₁ = u₁ ^ 2 / 2 := by
          rw [hu2, ← hv12] at hc2
          linear_combination -hc2 / 2
        refine Or.inr ⟨u₁ / 2, div_ne_zero hu1 (by norm_num), ?_⟩
        rw [← hv12, hv1] at hc0
        linear_combination -hc0

private lemma branch2a_sq {v : ℚ} (hv_pos : 0 < v)
    (σ₀ : AdjoinRoot (X ^ 4 - C (v ^ 2) : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C (v ^ 2) : ℚ[X])) :
    σ₀ ^ 2 = 1 := by
  let f : ℚ[X] := X ^ 4 - C (v ^ 2)
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  let g₁ : ℚ[X] := X ^ 2 - C v
  let g₂ : ℚ[X] := X ^ 2 + C v
  have hg₁_deg : g₁.natDegree = 2 := by
    have hlt : (C v : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]; omega
    rw [show g₁ = X ^ 2 - C v from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hg₂_deg : g₂.natDegree = 2 := by
    have hlt : (C v : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]; omega
    rw [show g₂ = X ^ 2 + C v from rfl, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  let B₁ := AdjoinRoot g₁
  let B₂ := AdjoinRoot g₂
  let t₁ : B₁ := AdjoinRoot.root g₁
  let t₂ : B₂ := AdjoinRoot.root g₂
  have ht₁2 : t₁ ^ 2 = algebraMap ℚ B₁ v := by
    have h0 : Polynomial.aeval t₁ g₁ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [g₁, map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have ht₂2 : t₂ ^ 2 = algebraMap ℚ B₂ (-v) := by
    have h0 : Polynomial.aeval t₂ g₂ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [g₂, map_add, map_pow, aeval_X, aeval_C] at h0
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  have hroot_prod : Polynomial.aeval (t₁, t₂) f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C]
    ext
    · change t₁ ^ 4 - (algebraMap ℚ B₁ v) ^ 2 = 0
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht₁2, sub_self]
    · change t₂ ^ 4 - (algebraMap ℚ B₂ v) ^ 2 = 0
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht₂2, map_neg, neg_sq, sub_self]
  let efwd : AdjoinRoot f →ₐ[ℚ] B₁ × B₂ := AdjoinRoot.liftHom f (t₁, t₂) hroot_prod
  have hefwd_root : efwd (AdjoinRoot.root f) = (t₁, t₂) := AdjoinRoot.liftHom_root f hroot_prod
  have hefwd_c : ∀ q : ℚ, efwd (algebraMap ℚ (AdjoinRoot f) q) = (algebraMap ℚ B₁ q, algebraMap ℚ B₂ q) :=
    fun q => efwd.commutes q
  have efwd_add : ∀ a b, efwd (a + b) = efwd a + efwd b := map_add efwd
  have efwd_sub : ∀ a b, efwd (a - b) = efwd a - efwd b := map_sub efwd
  have efwd_mul : ∀ a b, efwd (a * b) = efwd a * efwd b := map_mul efwd
  have efwd_pow : ∀ a (m : ℕ), efwd (a ^ m) = efwd a ^ m := map_pow efwd
  have hB₁ := deg2_repr g₁ hg₁_deg
  have hB₂ := deg2_repr g₂ hg₂_deg
  have hefwd_bij : Function.Bijective efwd := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hrep : ∃ c₀ c₁ c₂ c₃ : ℚ,
          x = algebraMap ℚ (AdjoinRoot f) c₀ + algebraMap ℚ (AdjoinRoot f) c₁ * AdjoinRoot.root f +
              algebraMap ℚ (AdjoinRoot f) c₂ * AdjoinRoot.root f ^ 2 +
              algebraMap ℚ (AdjoinRoot f) c₃ * AdjoinRoot.root f ^ 3 := deg4_repr (v ^ 2) x
      obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := hrep
      simp only [efwd_add, efwd_mul, efwd_pow, hefwd_c, hefwd_root] at hx
      have hx1 : algebraMap ℚ B₁ (c₀ + c₂ * v) + algebraMap ℚ B₁ (c₁ + c₃ * v) * t₁ = 0 := by
        have h := congrArg Prod.fst hx
        simp only [Prod.fst_add, Prod.fst_mul, prod_fst_pow, Prod.fst_zero] at h
        rw [show t₁ ^ 3 = t₁ ^ 2 * t₁ by ring, ht₁2] at h
        simp only [map_add, map_mul]
        linear_combination h
      have hx2 : algebraMap ℚ B₂ (c₀ - c₂ * v) + algebraMap ℚ B₂ (c₁ - c₃ * v) * t₂ = 0 := by
        have h := congrArg Prod.snd hx
        simp only [Prod.snd_add, Prod.snd_mul, prod_snd_pow, Prod.snd_zero] at h
        rw [show t₂ ^ 3 = t₂ ^ 2 * t₂ by ring, ht₂2] at h
        simp only [map_sub, map_mul, map_neg] at h ⊢
        linear_combination h
      obtain ⟨h1a, h1b⟩ := hB₁.2 _ _ hx1
      obtain ⟨h2a, h2b⟩ := hB₂.2 _ _ hx2
      have hc0 : c₀ = 0 := by linarith only [h1a, h2a]
      have hc1 : c₁ = 0 := by linarith only [h1b, h2b]
      have hc2 : c₂ = 0 := by
        have : 2 * v * c₂ = 0 := by linarith only [h1a, h2a]
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hv_ne)
      have hc3 : c₃ = 0 := by
        have : 2 * v * c₃ = 0 := by linarith only [h1b, h2b]
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hv_ne)
      rw [hc0, hc1, hc2, hc3]
      simp only [map_zero, zero_mul, add_zero]
    · intro y
      obtain ⟨p₁, q₁, hy1⟩ := hB₁.1 y.1
      obtain ⟨p₂, q₂, hy2⟩ := hB₂.1 y.2
      let α : AdjoinRoot f := AdjoinRoot.root f
      have hefwd_α : efwd α = (t₁, t₂) := hefwd_root
      let e₁ : AdjoinRoot f := algebraMap ℚ _ (2 * v)⁻¹ * (algebraMap ℚ _ v + α ^ 2)
      let e₂ : AdjoinRoot f := algebraMap ℚ _ (2 * v)⁻¹ * (algebraMap ℚ _ v - α ^ 2)
      refine ⟨(algebraMap ℚ _ p₁ + algebraMap ℚ _ q₁ * α) * e₁ +
              (algebraMap ℚ _ p₂ + algebraMap ℚ _ q₂ * α) * e₂, ?_⟩
      have he1 : efwd e₁ = (1, 0) := by
        simp only [e₁, efwd_mul, efwd_add, efwd_pow, hefwd_c, hefwd_α]
        ext
        · change algebraMap ℚ B₁ (2 * v)⁻¹ * (algebraMap ℚ B₁ v + t₁ ^ 2) = 1
          rw [ht₁2, ← map_add, ← map_mul]
          have : (2 * v)⁻¹ * (v + v) = 1 := by field_simp; ring
          rw [this, map_one]
        · change algebraMap ℚ B₂ (2 * v)⁻¹ * (algebraMap ℚ B₂ v + t₂ ^ 2) = 0
          rw [ht₂2, ← map_add, add_neg_cancel, map_zero, mul_zero]
      have he2 : efwd e₂ = (0, 1) := by
        simp only [e₂, efwd_mul, efwd_sub, efwd_pow, hefwd_c, hefwd_α]
        ext
        · change algebraMap ℚ B₁ (2 * v)⁻¹ * (algebraMap ℚ B₁ v - t₁ ^ 2) = 0
          rw [ht₁2, sub_self, mul_zero]
        · change algebraMap ℚ B₂ (2 * v)⁻¹ * (algebraMap ℚ B₂ v - t₂ ^ 2) = 1
          rw [ht₂2, ← map_sub, ← map_mul]
          have : (2 * v)⁻¹ * (v - -v) = 1 := by field_simp; ring
          rw [this, map_one]
      simp only [efwd_add, efwd_mul, hefwd_c, hefwd_α, he1, he2]
      ext
      · change (algebraMap ℚ B₁ p₁ + algebraMap ℚ B₁ q₁ * t₁) * 1 +
          (algebraMap ℚ B₁ p₂ + algebraMap ℚ B₁ q₂ * t₁) * 0 = y.1
        rw [mul_one, mul_zero, add_zero, hy1]
      · change (algebraMap ℚ B₂ p₁ + algebraMap ℚ B₂ q₁ * t₂) * 0 +
          (algebraMap ℚ B₂ p₂ + algebraMap ℚ B₂ q₂ * t₂) * 1 = y.2
        rw [mul_zero, mul_one, zero_add, hy2]
  let eB : AdjoinRoot f ≃ₐ[ℚ] B₁ × B₂ := AlgEquiv.ofBijective efwd hefwd_bij
  let σ : (B₁ × B₂) ≃ₐ[ℚ] (B₁ × B₂) := (eB.symm.trans σ₀).trans eB
  have hσc : ∀ q : ℚ, σ (algebraMap ℚ (B₁ × B₂) q) = algebraMap ℚ (B₁ × B₂) q :=
    fun q => σ.commutes q
  suffices hσ_sq : σ ^ 2 = 1 by
    ext x
    have hx := AlgEquiv.congr_fun hσ_sq (eB x)
    have hx' : eB (σ₀ (σ₀ x)) = eB x := by
      rw [sq, AlgEquiv.mul_apply, AlgEquiv.one_apply] at hx
      change eB (σ₀ (eB.symm (eB (σ₀ (eB.symm (eB x)))))) = eB x at hx
      rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hx
      exact hx
    exact eB.injective hx'
  obtain ⟨p₁, q₁, hσ1⟩ := hB₁.1 (σ (t₁, t₂)).1
  obtain ⟨p₂, q₂, hσ2⟩ := hB₂.1 (σ (t₁, t₂)).2
  have hq₁_ne : q₁ ≠ 0 := by
    intro hq0
    obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (eB.symm (σ.symm (t₁, 0)))
    have heq : (t₁, 0) = Polynomial.aeval (σ (t₁, t₂)) h := by
      have h1 : σ.symm (t₁, 0) = Polynomial.aeval (t₁, t₂) h := by
        have h2 := congrArg eB hh
        rw [AlgEquiv.apply_symm_apply, ← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply] at h2
        have hroot : eB (AdjoinRoot.root f) = (t₁, t₂) := hefwd_root
        rw [hroot] at h2
        exact h2.symm
      have h2 := congrArg σ h1
      rw [AlgEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply] at h2
      exact h2
    have hfst : t₁ = (Polynomial.aeval (σ (t₁, t₂)) h).1 := congrArg Prod.fst heq
    have hfst' : t₁ = Polynomial.aeval (σ (t₁, t₂)).1 h :=
      hfst.trans (Polynomial.aeval_algHom_apply (AlgHom.fst ℚ B₁ B₂) (σ (t₁, t₂)) h).symm
    rw [hσ1, hq0, map_zero, zero_mul, add_zero, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hfst'
    have h0 : algebraMap ℚ B₁ (h.eval p₁) + algebraMap ℚ B₁ (-1) * t₁ = 0 := by
      rw [map_neg, map_one, neg_one_mul, ← hfst', add_neg_cancel]
    have := (hB₁.2 _ _ h0).2
    norm_num at this
  have hq₂_ne : q₂ ≠ 0 := by
    intro hq0
    obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (eB.symm (σ.symm (0, t₂)))
    have heq : (0, t₂) = Polynomial.aeval (σ (t₁, t₂)) h := by
      have h1 : σ.symm (0, t₂) = Polynomial.aeval (t₁, t₂) h := by
        have h2 := congrArg eB hh
        rw [AlgEquiv.apply_symm_apply, ← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply] at h2
        have hroot : eB (AdjoinRoot.root f) = (t₁, t₂) := hefwd_root
        rw [hroot] at h2
        exact h2.symm
      have h2 := congrArg σ h1
      rw [AlgEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply] at h2
      exact h2
    have hsnd : t₂ = (Polynomial.aeval (σ (t₁, t₂)) h).2 := congrArg Prod.snd heq
    have hsnd' : t₂ = Polynomial.aeval (σ (t₁, t₂)).2 h :=
      hsnd.trans (Polynomial.aeval_algHom_apply (AlgHom.snd ℚ B₁ B₂) (σ (t₁, t₂)) h).symm
    rw [hσ2, hq0, map_zero, zero_mul, add_zero, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hsnd'
    have h0 : algebraMap ℚ B₂ (h.eval p₂) + algebraMap ℚ B₂ (-1) * t₂ = 0 := by
      rw [map_neg, map_one, neg_one_mul, ← hsnd', add_neg_cancel]
    have := (hB₂.2 _ _ h0).2
    norm_num at this
  have hpow4 : (σ (t₁, t₂)) ^ 4 = algebraMap ℚ (B₁ × B₂) (v ^ 2) := by
    rw [← map_pow]
    have h4 : (t₁, t₂) ^ 4 = algebraMap ℚ (B₁ × B₂) (v ^ 2) := by
      ext
      · change t₁ ^ 4 = algebraMap ℚ B₁ (v ^ 2)
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht₁2, ← map_pow]
      · change t₂ ^ 4 = algebraMap ℚ B₂ (v ^ 2)
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht₂2, ← map_pow, neg_sq]
    rw [h4, hσc]
  have h1pow4 : (σ (t₁, t₂)).1 ^ 4 = algebraMap ℚ B₁ (v ^ 2) := congrArg Prod.fst hpow4
  have h2pow4 : (σ (t₁, t₂)).2 ^ 4 = algebraMap ℚ B₂ (v ^ 2) := congrArg Prod.snd hpow4
  have h1eq : algebraMap ℚ B₁ ((p₁ ^ 2 + v * q₁ ^ 2) ^ 2 + 4 * v * p₁ ^ 2 * q₁ ^ 2 - v ^ 2) +
      algebraMap ℚ B₁ (4 * p₁ * q₁ * (p₁ ^ 2 + v * q₁ ^ 2)) * t₁ = 0 := by
    have hsq1 : (σ (t₁, t₂)).1 ^ 2 =
        algebraMap ℚ B₁ (p₁ ^ 2 + v * q₁ ^ 2) + algebraMap ℚ B₁ (2 * p₁ * q₁) * t₁ := by
      rw [hσ1]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (algebraMap ℚ B₁ q₁ ^ 2) * ht₁2
    have hq4 : (σ (t₁, t₂)).1 ^ 4 = ((σ (t₁, t₂)).1 ^ 2) ^ 2 := by ring
    rw [hq4, hsq1] at h1pow4
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h1pow4 ⊢
    linear_combination h1pow4 - (2 * algebraMap ℚ B₁ p₁ * algebraMap ℚ B₁ q₁) ^ 2 * ht₁2
  obtain ⟨h1a, h1b⟩ := hB₁.2 _ _ h1eq
  have hp₁0 : p₁ = 0 := by
    have hpos : 0 < p₁ ^ 2 + v * q₁ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg p₁) (mul_pos hv_pos (sq_pos_of_ne_zero hq₁_ne))
    have h4 : 4 * q₁ * (p₁ ^ 2 + v * q₁ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hq₁_ne) (ne_of_gt hpos)
    have hfac : p₁ * (4 * q₁ * (p₁ ^ 2 + v * q₁ ^ 2)) = 0 := by linear_combination h1b
    exact (mul_eq_zero.mp hfac).resolve_right h4
  have hq₁_sq : q₁ ^ 2 = 1 := by
    rw [hp₁0] at h1a
    have hq4 : v ^ 2 * (q₁ ^ 2 - 1) * (q₁ ^ 2 + 1) = 0 := by linear_combination h1a
    have h1 : q₁ ^ 2 - 1 = 0 := by
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
      have hpos : q₁ ^ 2 + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q₁) one_pos)
      have := (mul_eq_zero.mp hq4).resolve_right hpos
      exact (mul_eq_zero.mp this).resolve_left hv2
    exact sub_eq_zero.mp h1
  have h2eq : algebraMap ℚ B₂ ((p₂ ^ 2 - v * q₂ ^ 2) ^ 2 - 4 * v * p₂ ^ 2 * q₂ ^ 2 - v ^ 2) +
      algebraMap ℚ B₂ (4 * p₂ * q₂ * (p₂ ^ 2 - v * q₂ ^ 2)) * t₂ = 0 := by
    have hsq2 : (σ (t₁, t₂)).2 ^ 2 =
        algebraMap ℚ B₂ (p₂ ^ 2 - v * q₂ ^ 2) + algebraMap ℚ B₂ (2 * p₂ * q₂) * t₂ := by
      rw [hσ2]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      have ht2' : t₂ ^ 2 = -algebraMap ℚ B₂ v := by rw [ht₂2, map_neg]
      linear_combination (algebraMap ℚ B₂ q₂ ^ 2) * ht2'
    have hq4 : (σ (t₁, t₂)).2 ^ 4 = ((σ (t₁, t₂)).2 ^ 2) ^ 2 := by ring
    rw [hq4, hsq2] at h2pow4
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h2pow4 ⊢
    have ht2' : t₂ ^ 2 = -algebraMap ℚ B₂ v := by rw [ht₂2, map_neg]
    linear_combination h2pow4 - (2 * algebraMap ℚ B₂ p₂ * algebraMap ℚ B₂ q₂) ^ 2 * ht2'
  obtain ⟨h2a, h2b⟩ := hB₂.2 _ _ h2eq
  have hp₂0 : p₂ = 0 := by
    by_contra hp2
    have hsub0 : p₂ ^ 2 - v * q₂ ^ 2 = 0 := by
      have h4 : 4 * p₂ * q₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp2) hq₂_ne
      exact (mul_eq_zero.mp h2b).resolve_left h4
    rw [hsub0] at h2a
    have hnonneg : 0 ≤ 4 * v * p₂ ^ 2 * q₂ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hv_pos)) (sq_nonneg p₂)) (sq_nonneg q₂)
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
    linarith only [h2a, hnonneg, hv2_pos]
  have hq₂_sq : q₂ ^ 2 = 1 := by
    rw [hp₂0] at h2a
    have hq4 : v ^ 2 * (q₂ ^ 2 - 1) * (q₂ ^ 2 + 1) = 0 := by linear_combination h2a
    have h1 : q₂ ^ 2 - 1 = 0 := by
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
      have hpos : q₂ ^ 2 + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q₂) one_pos)
      have := (mul_eq_zero.mp hq4).resolve_right hpos
      exact (mul_eq_zero.mp this).resolve_left hv2
    exact sub_eq_zero.mp h1
  have hσ_t : σ (t₁, t₂) = (algebraMap ℚ B₁ q₁ * t₁, algebraMap ℚ B₂ q₂ * t₂) := by
    ext
    · rw [hσ1, hp₁0, map_zero, zero_add]
    · rw [hσ2, hp₂0, map_zero, zero_add]
  have hσ_t2 : σ ((t₁, t₂) ^ 2) = (t₁, t₂) ^ 2 := by
    rw [map_pow, hσ_t]
    ext
    · change (algebraMap ℚ B₁ q₁ * t₁) ^ 2 = t₁ ^ 2
      rw [mul_pow, ← map_pow, hq₁_sq, map_one, one_mul]
    · change (algebraMap ℚ B₂ q₂ * t₂) ^ 2 = t₂ ^ 2
      rw [mul_pow, ← map_pow, hq₂_sq, map_one, one_mul]
  have hσ_e1 : σ (1, 0) = (1, 0) := by
    have h10 : ((1 : B₁), (0 : B₂)) =
        algebraMap ℚ (B₁ × B₂) (2 * v)⁻¹ * (algebraMap ℚ (B₁ × B₂) v + (t₁, t₂) ^ 2) := by
      ext
      · change (1 : B₁) = algebraMap ℚ B₁ (2 * v)⁻¹ * (algebraMap ℚ B₁ v + t₁ ^ 2)
        rw [ht₁2, ← map_add, ← map_mul]
        have : (2 * v)⁻¹ * (v + v) = 1 := by field_simp; ring
        rw [this, map_one]
      · change (0 : B₂) = algebraMap ℚ B₂ (2 * v)⁻¹ * (algebraMap ℚ B₂ v + t₂ ^ 2)
        rw [ht₂2, ← map_add, add_neg_cancel, map_zero, mul_zero]
    rw [h10, map_mul, map_add, hσc, hσc, hσ_t2]
  have hσ_e2 : σ (0, 1) = (0, 1) := by
    have h01 : ((0 : B₁), (1 : B₂)) = 1 - (1, 0) := by ext <;> simp
    rw [h01, map_sub, map_one, hσ_e1]
  have hσ_t10 : σ (t₁, 0) = (algebraMap ℚ B₁ q₁ * t₁, 0) := by
    have h1 : (t₁, (0 : B₂)) = (1, 0) * (t₁, t₂) := by ext <;> simp only [Prod.fst_mul, Prod.snd_mul, one_mul, zero_mul]
    rw [h1, map_mul, hσ_e1, hσ_t]
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, one_mul, zero_mul]
  have hσ_0t2 : σ (0, t₂) = (0, algebraMap ℚ B₂ q₂ * t₂) := by
    have h1 : ((0 : B₁), t₂) = (0, 1) * (t₁, t₂) := by ext <;> simp only [Prod.fst_mul, Prod.snd_mul, one_mul, zero_mul]
    rw [h1, map_mul, hσ_e2, hσ_t]
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, one_mul, zero_mul]
  have σ_add : ∀ a b, σ (a + b) = σ a + σ b := map_add σ
  have σ_mul : ∀ a b, σ (a * b) = σ a * σ b := map_mul σ
  apply AlgEquiv.ext
  intro x
  obtain ⟨a₁, b₁, hx1⟩ := hB₁.1 x.1
  obtain ⟨a₂, b₂, hx2⟩ := hB₂.1 x.2
  have hx_decomp : x = algebraMap ℚ (B₁ × B₂) a₁ * (1, 0) + algebraMap ℚ (B₁ × B₂) b₁ * (t₁, 0) +
      algebraMap ℚ (B₁ × B₂) a₂ * (0, 1) + algebraMap ℚ (B₁ × B₂) b₂ * (0, t₂) := by
    ext
    · change x.1 = algebraMap ℚ B₁ a₁ * 1 + algebraMap ℚ B₁ b₁ * t₁ +
        algebraMap ℚ B₁ a₂ * 0 + algebraMap ℚ B₁ b₂ * 0
      rw [mul_one, mul_zero, mul_zero, add_zero, add_zero, hx1]
    · change x.2 = algebraMap ℚ B₂ a₁ * 0 + algebraMap ℚ B₂ b₁ * 0 +
        algebraMap ℚ B₂ a₂ * 1 + algebraMap ℚ B₂ b₂ * t₂
      rw [mul_zero, mul_zero, add_zero, zero_add, mul_one, hx2]
  have hσ_x : σ x = algebraMap ℚ (B₁ × B₂) a₁ * (1, 0) +
      algebraMap ℚ (B₁ × B₂) (b₁ * q₁) * (t₁, 0) +
      algebraMap ℚ (B₁ × B₂) a₂ * (0, 1) +
      algebraMap ℚ (B₁ × B₂) (b₂ * q₂) * (0, t₂) := by
    conv_lhs => rw [hx_decomp]
    simp only [σ_add, σ_mul, hσc, hσ_e1, hσ_e2, hσ_t10, hσ_0t2]
    ext
    · change algebraMap ℚ B₁ a₁ * 1 + algebraMap ℚ B₁ b₁ * (algebraMap ℚ B₁ q₁ * t₁) +
        algebraMap ℚ B₁ a₂ * 0 + algebraMap ℚ B₁ b₂ * 0 =
        algebraMap ℚ B₁ a₁ * 1 + algebraMap ℚ B₁ (b₁ * q₁) * t₁ +
        algebraMap ℚ B₁ a₂ * 0 + algebraMap ℚ B₁ (b₂ * q₂) * 0
      simp only [map_mul, mul_assoc, mul_zero]
    · change algebraMap ℚ B₂ a₁ * 0 + algebraMap ℚ B₂ b₁ * 0 +
        algebraMap ℚ B₂ a₂ * 1 + algebraMap ℚ B₂ b₂ * (algebraMap ℚ B₂ q₂ * t₂) =
        algebraMap ℚ B₂ a₁ * 0 + algebraMap ℚ B₂ (b₁ * q₁) * 0 +
        algebraMap ℚ B₂ a₂ * 1 + algebraMap ℚ B₂ (b₂ * q₂) * t₂
      simp only [map_mul, mul_assoc, mul_zero]
  change σ (σ x) = x
  rw [hσ_x]
  simp only [σ_add, σ_mul, hσc, hσ_e1, hσ_e2, hσ_t10, hσ_0t2]
  rw [hx_decomp]
  ext
  · change algebraMap ℚ B₁ a₁ * 1 + algebraMap ℚ B₁ (b₁ * q₁) * (algebraMap ℚ B₁ q₁ * t₁) +
      algebraMap ℚ B₁ a₂ * 0 + algebraMap ℚ B₁ (b₂ * q₂) * 0 =
      algebraMap ℚ B₁ a₁ * 1 + algebraMap ℚ B₁ b₁ * t₁ +
      algebraMap ℚ B₁ a₂ * 0 + algebraMap ℚ B₁ b₂ * 0
    have hmul : algebraMap ℚ B₁ (b₁ * q₁) * (algebraMap ℚ B₁ q₁ * t₁) = algebraMap ℚ B₁ b₁ * t₁ := by
      rw [← mul_assoc, ← map_mul, show b₁ * q₁ * q₁ = b₁ * q₁ ^ 2 by ring, hq₁_sq, mul_one]
    rw [hmul]
    simp only [mul_zero]
  · change algebraMap ℚ B₂ a₁ * 0 + algebraMap ℚ B₂ (b₁ * q₁) * 0 +
      algebraMap ℚ B₂ a₂ * 1 + algebraMap ℚ B₂ (b₂ * q₂) * (algebraMap ℚ B₂ q₂ * t₂) =
      algebraMap ℚ B₂ a₁ * 0 + algebraMap ℚ B₂ b₁ * 0 +
      algebraMap ℚ B₂ a₂ * 1 + algebraMap ℚ B₂ b₂ * t₂
    have hmul : algebraMap ℚ B₂ (b₂ * q₂) * (algebraMap ℚ B₂ q₂ * t₂) = algebraMap ℚ B₂ b₂ * t₂ := by
      rw [← mul_assoc, ← map_mul, show b₂ * q₂ * q₂ = b₂ * q₂ ^ 2 by ring, hq₂_sq, mul_one]
    rw [hmul]
    simp only [mul_zero]

private lemma branch2b_nonabelian {k : ℚ} (hk_ne : k ≠ 0) :
    ∃ σ₁ σ₂ : AdjoinRoot (X ^ 4 - C (-4 * k ^ 4) : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C (-4 * k ^ 4) : ℚ[X]),
      σ₁ * σ₂ ≠ σ₂ * σ₁ := by
  let f : ℚ[X] := X ^ 4 - C (-4 * k ^ 4)
  let gI : ℚ[X] := X ^ 2 + 1
  have hgI_deg : gI.natDegree = 2 := by
    have hlt : (1 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; omega
    rw [show gI = X ^ 2 + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  let K := AdjoinRoot gI
  let j : K := AdjoinRoot.root gI
  have hj2 : j ^ 2 = -1 := by
    have h0 : Polynomial.aeval j gI = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [gI, map_add, map_pow, map_one, aeval_X] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hK := deg2_repr gI hgI_deg
  let r₁ : K := algebraMap ℚ K k * (1 + j)
  let r₂ : K := algebraMap ℚ K k * (-1 + j)
  have hr₁_sq : r₁ ^ 2 = algebraMap ℚ K (2 * k ^ 2) * j := by
    simp only [r₁, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K k ^ 2) * hj2
  have hr₂_sq : r₂ ^ 2 = algebraMap ℚ K (-2 * k ^ 2) * j := by
    simp only [r₂, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K k ^ 2) * hj2
  have hroot_prod : Polynomial.aeval (r₁, r₂) f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C]
    ext
    · change r₁ ^ 4 - algebraMap ℚ K (-4 * k ^ 4) = 0
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr₁_sq, mul_pow, hj2]
      simp only [map_mul, map_neg, map_pow, map_ofNat]
      ring
    · change r₂ ^ 4 - algebraMap ℚ K (-4 * k ^ 4) = 0
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr₂_sq, mul_pow, hj2]
      simp only [map_mul, map_neg, map_pow, map_ofNat]
      ring
  let efwd : AdjoinRoot f →ₐ[ℚ] K × K := AdjoinRoot.liftHom f (r₁, r₂) hroot_prod
  have hefwd_root : efwd (AdjoinRoot.root f) = (r₁, r₂) := AdjoinRoot.liftHom_root f hroot_prod
  have hefwd_c : ∀ q : ℚ, efwd (algebraMap ℚ (AdjoinRoot f) q) = (algebraMap ℚ K q, algebraMap ℚ K q) :=
    fun q => efwd.commutes q
  have efwd_add : ∀ a b, efwd (a + b) = efwd a + efwd b := map_add efwd
  have efwd_sub : ∀ a b, efwd (a - b) = efwd a - efwd b := map_sub efwd
  have efwd_mul : ∀ a b, efwd (a * b) = efwd a * efwd b := map_mul efwd
  have efwd_pow : ∀ a (m : ℕ), efwd (a ^ m) = efwd a ^ m := map_pow efwd
  have efwd_one : efwd 1 = 1 := map_one efwd
  have hr₁3 : r₁ ^ 3 = algebraMap ℚ K (-2 * k ^ 3) + algebraMap ℚ K (2 * k ^ 3) * j := by
    rw [show r₁ ^ 3 = r₁ ^ 2 * r₁ by ring, hr₁_sq]
    simp only [r₁, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (2 * algebraMap ℚ K k ^ 3) * hj2
  have hr₂3 : r₂ ^ 3 = algebraMap ℚ K (2 * k ^ 3) + algebraMap ℚ K (2 * k ^ 3) * j := by
    rw [show r₂ ^ 3 = r₂ ^ 2 * r₂ by ring, hr₂_sq]
    simp only [r₂, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (-2 * algebraMap ℚ K k ^ 3) * hj2
  have hefwd_bij : Function.Bijective efwd := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hrep : ∃ c₀ c₁ c₂ c₃ : ℚ,
          x = algebraMap ℚ (AdjoinRoot f) c₀ + algebraMap ℚ (AdjoinRoot f) c₁ * AdjoinRoot.root f +
              algebraMap ℚ (AdjoinRoot f) c₂ * AdjoinRoot.root f ^ 2 +
              algebraMap ℚ (AdjoinRoot f) c₃ * AdjoinRoot.root f ^ 3 := deg4_repr (-4 * k ^ 4) x
      obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := hrep
      simp only [efwd_add, efwd_mul, efwd_pow, hefwd_c, hefwd_root] at hx
      have hx1 : algebraMap ℚ K (c₀ + c₁ * k - 2 * c₃ * k ^ 3) +
          algebraMap ℚ K (c₁ * k + 2 * c₂ * k ^ 2 + 2 * c₃ * k ^ 3) * j = 0 := by
        have h := congrArg Prod.fst hx
        simp only [Prod.fst_add, Prod.fst_mul, prod_fst_pow, Prod.fst_zero] at h
        rw [hr₁_sq, hr₁3] at h
        simp only [r₁, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] at h ⊢
        linear_combination h
      have hx2 : algebraMap ℚ K (c₀ - c₁ * k + 2 * c₃ * k ^ 3) +
          algebraMap ℚ K (c₁ * k - 2 * c₂ * k ^ 2 + 2 * c₃ * k ^ 3) * j = 0 := by
        have h := congrArg Prod.snd hx
        simp only [Prod.snd_add, Prod.snd_mul, prod_snd_pow, Prod.snd_zero] at h
        rw [hr₂_sq, hr₂3] at h
        simp only [r₂, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] at h ⊢
        linear_combination h
      obtain ⟨h1a, h1b⟩ := hK.2 _ _ hx1
      obtain ⟨h2a, h2b⟩ := hK.2 _ _ hx2
      have hc0 : c₀ = 0 := by linarith only [h1a, h2a]
      have hc2 : c₂ = 0 := by
        have : 4 * k ^ 2 * c₂ = 0 := by linarith only [h1b, h2b]
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk_ne))
      have hc1 : c₁ = 0 := by
        have : 2 * k * c₁ = 0 := by
          rw [hc0] at h1a
          rw [hc2] at h1b
          linear_combination h1a + h1b
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hk_ne)
      have hc3 : c₃ = 0 := by
        have : 2 * k ^ 3 * c₃ = 0 := by
          rw [hc0, hc1] at h1a
          linear_combination -h1a
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk_ne))
      rw [hc0, hc1, hc2, hc3]
      simp only [map_zero, zero_mul, add_zero]
    · intro y
      obtain ⟨p₁, q₁, hy1⟩ := hK.1 y.1
      obtain ⟨p₂, q₂, hy2⟩ := hK.1 y.2
      let α : AdjoinRoot f := AdjoinRoot.root f
      have hefwd_α : efwd α = (r₁, r₂) := hefwd_root
      let s : AdjoinRoot f := algebraMap ℚ _ (4 * k ^ 3)⁻¹ * (algebraMap ℚ _ (2 * k ^ 2) * α - α ^ 3)
      let e₁ : AdjoinRoot f := algebraMap ℚ _ (2 : ℚ)⁻¹ * (1 + s)
      let e₂ : AdjoinRoot f := algebraMap ℚ _ (2 : ℚ)⁻¹ * (1 - s)
      let jj : AdjoinRoot f := algebraMap ℚ _ (2 * k ^ 2)⁻¹ * α ^ 2
      have hs : efwd s = (1, -1) := by
        simp only [s, efwd_mul, efwd_sub, efwd_pow, hefwd_c, hefwd_α]
        ext
        · change algebraMap ℚ K (4 * k ^ 3)⁻¹ * (algebraMap ℚ K (2 * k ^ 2) * r₁ - r₁ ^ 3) = 1
          rw [hr₁3]
          simp only [r₁]
          have hval : algebraMap ℚ K (2 * k ^ 2) * (algebraMap ℚ K k * (1 + j)) -
              (algebraMap ℚ K (-2 * k ^ 3) + algebraMap ℚ K (2 * k ^ 3) * j) =
              algebraMap ℚ K (4 * k ^ 3) := by
            simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
          rw [hval, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk_ne)), map_one]
        · change algebraMap ℚ K (4 * k ^ 3)⁻¹ * (algebraMap ℚ K (2 * k ^ 2) * r₂ - r₂ ^ 3) = -1
          rw [hr₂3]
          simp only [r₂]
          have hval : algebraMap ℚ K (2 * k ^ 2) * (algebraMap ℚ K k * (-1 + j)) -
              (algebraMap ℚ K (2 * k ^ 3) + algebraMap ℚ K (2 * k ^ 3) * j) =
              -algebraMap ℚ K (4 * k ^ 3) := by
            simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
          rw [hval, mul_neg, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk_ne)), map_one]
      have he1 : efwd e₁ = (1, 0) := by
        simp only [e₁, efwd_mul, efwd_add, efwd_one, hefwd_c, hs]
        ext
        · change algebraMap ℚ K (2 : ℚ)⁻¹ * (1 + 1) = 1
          rw [← map_one (algebraMap ℚ K), ← map_add, ← map_mul,
            show (2 : ℚ)⁻¹ * (1 + 1) = 1 by norm_num, map_one]
        · change algebraMap ℚ K (2 : ℚ)⁻¹ * (1 + -1) = 0
          rw [add_neg_cancel, mul_zero]
      have he2 : efwd e₂ = (0, 1) := by
        simp only [e₂, efwd_mul, efwd_sub, efwd_one, hefwd_c, hs]
        ext
        · change algebraMap ℚ K (2 : ℚ)⁻¹ * (1 - 1) = 0
          rw [sub_self, mul_zero]
        · change algebraMap ℚ K (2 : ℚ)⁻¹ * (1 - -1) = 1
          rw [← map_one (algebraMap ℚ K), ← map_neg, ← map_sub, ← map_mul,
            show (2 : ℚ)⁻¹ * (1 - -1) = 1 by norm_num, map_one]
      have hjj : efwd jj = (j, -j) := by
        simp only [jj, efwd_mul, efwd_pow, hefwd_c, hefwd_α]
        ext
        · change algebraMap ℚ K (2 * k ^ 2)⁻¹ * r₁ ^ 2 = j
          rw [hr₁_sq, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk_ne)), map_one, one_mul]
        · change algebraMap ℚ K (2 * k ^ 2)⁻¹ * r₂ ^ 2 = -j
          rw [hr₂_sq, ← mul_assoc, ← map_mul]
          have : (2 * k ^ 2)⁻¹ * (-2 * k ^ 2) = -1 := by field_simp
          rw [this, map_neg, map_one, neg_one_mul]
      refine ⟨(algebraMap ℚ _ p₁ + algebraMap ℚ _ q₁ * jj) * e₁ +
              (algebraMap ℚ _ p₂ - algebraMap ℚ _ q₂ * jj) * e₂, ?_⟩
      simp only [efwd_add, efwd_sub, efwd_mul, hefwd_c, he1, he2, hjj]
      ext
      · change (algebraMap ℚ K p₁ + algebraMap ℚ K q₁ * j) * 1 +
          (algebraMap ℚ K p₂ - algebraMap ℚ K q₂ * j) * 0 = y.1
        rw [mul_one, mul_zero, add_zero, hy1]
      · change (algebraMap ℚ K p₁ + algebraMap ℚ K q₁ * (-j)) * 0 +
          (algebraMap ℚ K p₂ - algebraMap ℚ K q₂ * (-j)) * 1 = y.2
        rw [mul_zero, mul_one, zero_add, mul_neg, sub_neg_eq_add, hy2]
  let eK : AdjoinRoot f ≃ₐ[ℚ] K × K := AlgEquiv.ofBijective efwd hefwd_bij
  have hconj_root : Polynomial.aeval (-j) gI = 0 := by
    simp only [gI, map_add, map_pow, map_one, aeval_X]
    linear_combination hj2
  have hlift_j : AdjoinRoot.liftHom gI (-j) hconj_root j = -j :=
    AdjoinRoot.liftHom_root gI hconj_root
  let conjK : K ≃ₐ[ℚ] K :=
    AlgEquiv.ofAlgHom
      (AdjoinRoot.liftHom gI (-j) hconj_root)
      (AdjoinRoot.liftHom gI (-j) hconj_root)
      (by
        apply AdjoinRoot.algHom_ext
        change AdjoinRoot.liftHom gI (-j) hconj_root (AdjoinRoot.liftHom gI (-j) hconj_root j) = j
        rw [hlift_j, map_neg, hlift_j, neg_neg])
      (by
        apply AdjoinRoot.algHom_ext
        change AdjoinRoot.liftHom gI (-j) hconj_root (AdjoinRoot.liftHom gI (-j) hconj_root j) = j
        rw [hlift_j, map_neg, hlift_j, neg_neg])
  let swapE : (K × K) ≃ₐ[ℚ] (K × K) :=
    { toFun := fun p => (p.2, p.1)
      invFun := fun p => (p.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let conj1E : (K × K) ≃ₐ[ℚ] (K × K) :=
    { toFun := fun p => (conjK p.1, p.2)
      invFun := fun p => (conjK.symm p.1, p.2)
      left_inv := fun p => by ext <;> simp only [AlgEquiv.symm_apply_apply]
      right_inv := fun p => by ext <;> simp only [AlgEquiv.apply_symm_apply]
      map_mul' := fun p q => by ext <;> simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      map_add' := fun p q => by ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]
      commutes' := fun r => Prod.ext (conjK.commutes r) rfl }
  let σ₁ : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f := (eK.trans swapE).trans eK.symm
  let σ₂ : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f := (eK.trans conj1E).trans eK.symm
  refine ⟨σ₁, σ₂, fun heq => ?_⟩
  have hval' : swapE (conj1E (j, 1)) = conj1E (swapE (j, 1)) := by
    have h1 : eK ((σ₁ * σ₂) (eK.symm (j, 1))) = eK ((σ₂ * σ₁) (eK.symm (j, 1))) :=
      congrArg eK (AlgEquiv.congr_fun heq (eK.symm (j, 1)))
    simpa only [σ₁, σ₂, AlgEquiv.mul_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.symm_apply_apply] using h1
  have hconj_j : conjK j = -j := hlift_j
  have hconj_1 : conjK 1 = 1 := map_one conjK
  change (1, conjK j) = (conjK 1, j) at hval'
  rw [hconj_j, hconj_1] at hval'
  have hsnd : -j = j := congrArg Prod.snd hval'
  have h0 : algebraMap ℚ K 0 + algebraMap ℚ K 2 * j = 0 := by
    simp only [map_zero, zero_add, map_ofNat]
    linear_combination -hsnd
  have := (hK.2 0 2 h0).2
  norm_num at this

/- Let $D \in \mathbb{Z}$ be a squarefree integer and let $a \in \mathbb{Q}$ be a nonzero rational number.
Show that $\mathbb{Q}(\sqrt{a\sqrt D})$ cannot be a cyclic extension of degree $4$ over $\mathbb{Q}$.-/
theorem isEmpty_adjoinRoot_zMod_four {d : ℤ} (hd : Squarefree d) {a : ℚ} (ha : a ≠ 0) :
    IsEmpty ((AdjoinRoot ((a⁻¹ • X ^ 2) ^ 2 - C (d : ℚ)) ≃ₐ[ℚ]
      AdjoinRoot ((a⁻¹ • X ^ 2) ^ 2 - C (d : ℚ))) ≃* Multiplicative (ZMod 4)) := by
  let f₀ : ℚ[X] := (a⁻¹ • X ^ 2) ^ 2 - C (d : ℚ)
  let c : ℚ := a ^ 2 * (d : ℚ)
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hd0
  let f : ℚ[X] := X ^ 4 - C c
  have hf_eq : f = C (a ^ 2) * f₀ := by
    simp only [f, f₀, c, smul_eq_C_mul, mul_pow, ← pow_mul, ← C_pow, mul_sub, ← mul_assoc, ← C_mul]
    have h1 : a ^ 2 * a⁻¹ ^ 2 = 1 := by field_simp
    rw [h1, map_one, one_mul]
  have hf₀_eq : f₀ = C (a⁻¹ ^ 2) * f := by
    rw [hf_eq, ← mul_assoc, ← C_mul]
    have h1 : a⁻¹ ^ 2 * a ^ 2 = 1 := by field_simp
    rw [h1, map_one, one_mul]
  have hf_root_f₀ : Polynomial.aeval (AdjoinRoot.root f) f₀ = 0 := by
    rw [hf₀_eq, map_mul, AdjoinRoot.aeval_eq f, AdjoinRoot.mk_self, mul_zero]
  have hf₀_root_f : Polynomial.aeval (AdjoinRoot.root f₀) f = 0 := by
    rw [hf_eq, map_mul, AdjoinRoot.aeval_eq f₀, AdjoinRoot.mk_self, mul_zero]
  let e₀ : AdjoinRoot f₀ ≃ₐ[ℚ] AdjoinRoot f :=
    AlgEquiv.ofAlgHom
      (AdjoinRoot.liftHom f₀ (AdjoinRoot.root f) hf_root_f₀)
      (AdjoinRoot.liftHom f (AdjoinRoot.root f₀) hf₀_root_f)
      (by apply AdjoinRoot.algHom_ext; simp only [AlgHom.comp_apply, AdjoinRoot.liftHom_root, AlgHom.id_apply])
      (by apply AdjoinRoot.algHom_ext; simp only [AlgHom.comp_apply, AdjoinRoot.liftHom_root, AlgHom.id_apply])
  constructor
  intro φ₀
  let conjAut : (AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f) ≃* (AdjoinRoot f₀ ≃ₐ[ℚ] AdjoinRoot f₀) :=
    { toFun := fun σ => (e₀.trans σ).trans e₀.symm
      invFun := fun τ => (e₀.symm.trans τ).trans e₀
      left_inv := fun σ => by ext x; simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
      right_inv := fun τ => by ext x; simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
      map_mul' := fun σ₁ σ₂ => by
        ext x
        change e₀.symm ((σ₁ * σ₂) (e₀ x)) = e₀.symm (σ₁ (e₀ (e₀.symm (σ₂ (e₀ x)))))
        rw [AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply] }
  have hmain : ∀ (c : ℚ), c ≠ 0 →
      IsEmpty ((AdjoinRoot (X ^ 4 - C c : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C c : ℚ[X])) ≃*
        Multiplicative (ZMod 4)) := by
    intro c hc
    constructor
    intro φ
    have hcomm : ∀ σ τ : AdjoinRoot (X ^ 4 - C c : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C c : ℚ[X]),
        σ * τ = τ * σ := by
      intro σ τ
      apply φ.injective
      rw [map_mul, map_mul, mul_comm]
    have hex_sq_ne : ∃ σ : AdjoinRoot (X ^ 4 - C c : ℚ[X]) ≃ₐ[ℚ] AdjoinRoot (X ^ 4 - C c : ℚ[X]),
        σ ^ 2 ≠ 1 := by
      refine ⟨φ.symm (Multiplicative.ofAdd (1 : ZMod 4)), ?_⟩
      intro hsq
      have h1 := congrArg φ hsq
      rw [map_pow, MulEquiv.apply_symm_apply, φ.map_one] at h1
      have h2 : (1 + 1 : ZMod 4) = 0 := by
        have h3 := congrArg Multiplicative.toAdd h1
        rwa [sq, toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
      revert h2; decide
    by_cases hirr : Irreducible (X ^ 4 - C c : ℚ[X])
    · obtain ⟨σ, hσ⟩ := hex_sq_ne
      exact hσ (branch1_irred hc hirr σ)
    · rcases reducible_dichotomy hc hirr with ⟨v, hv_pos, rfl⟩ | ⟨k, hk_ne, rfl⟩
      · obtain ⟨σ, hσ⟩ := hex_sq_ne
        exact hσ (branch2a_sq hv_pos σ)
      · obtain ⟨σ₁, σ₂, hne⟩ := branch2b_nonabelian hk_ne
        exact hne (hcomm σ₁ σ₂)
  exact (hmain c hc).false (conjAut.trans φ₀)
