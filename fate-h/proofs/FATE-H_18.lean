import Mathlib

open MvPolynomial

private lemma eq_C_mul_X_add_C_of_natDegree_eq_one {R : Type*} [Semiring R]
    (q : Polynomial R) (hq : q.natDegree = 1) :
    q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · have hz : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0, h1, Ne.symm h1, hz]

private lemma irreducible_X_sq_add_C {R : Type*} [CommRing R] [IsDomain R] (A : R)
    (hnsq : ∀ B : R, B ^ 2 ≠ -A) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C A : Polynomial R) := by
  set P : Polynomial R := Polynomial.X ^ 2 + Polynomial.C A
  have hcoeff2P : P.coeff 2 = 1 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hP0 : P ≠ 0 := by
    intro h
    have hc : P.coeff 2 = (0 : Polynomial R).coeff 2 := congrArg (fun q => q.coeff 2) h
    rw [hcoeff2P, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hPnotunit : ¬ IsUnit P := by
    intro hu
    rw [Polynomial.isUnit_iff] at hu
    rcases hu with ⟨r, -, hr⟩
    have hc : (Polynomial.C r).coeff 2 = P.coeff 2 := congrArg (fun q => q.coeff 2) hr
    rw [hcoeff2P, Polynomial.coeff_C] at hc
    norm_num at hc
  have hdegP : P.natDegree = 2 := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_C]
      norm_num
  refine ⟨hPnotunit, ?_⟩
  intro f g hfg
  have hf_ne : f ≠ 0 := fun hf => hP0 (by rw [hfg, hf, zero_mul])
  have hg_ne : g ≠ 0 := fun hg => hP0 (by rw [hfg, hg, mul_zero])
  have hdegsum : f.natDegree + g.natDegree = 2 := by
    have hm := Polynomial.natDegree_mul hf_ne hg_ne
    rw [← hfg, hdegP] at hm
    omega
  have hunit_of_f_zero : f.natDegree = 0 → IsUnit f := by
    intro hf0
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hmul : f.coeff 0 * g.coeff 2 = 1 := by
      have hc : P.coeff 2 = (f * g).coeff 2 := congrArg (fun q => q.coeff 2) hfg
      rw [hfC, Polynomial.coeff_C_mul] at hc
      exact hc.symm.trans hcoeff2P
    rw [Polynomial.isUnit_iff]
    exact ⟨f.coeff 0, ⟨⟨f.coeff 0, g.coeff 2, hmul, by rwa [mul_comm]⟩, rfl⟩, hfC.symm⟩
  have hunit_of_g_zero : g.natDegree = 0 → IsUnit g := by
    intro hg0
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hmul : f.coeff 2 * g.coeff 0 = 1 := by
      have hc : P.coeff 2 = (f * g).coeff 2 := congrArg (fun q => q.coeff 2) hfg
      rw [hgC, Polynomial.coeff_mul_C] at hc
      exact hc.symm.trans hcoeff2P
    rw [Polynomial.isUnit_iff]
    exact ⟨g.coeff 0, ⟨⟨g.coeff 0, f.coeff 2, by rwa [mul_comm], hmul⟩, rfl⟩, hgC.symm⟩
  by_cases hf0 : f.natDegree = 0
  · exact Or.inl (hunit_of_f_zero hf0)
  · by_cases hg0 : g.natDegree = 0
    · exact Or.inr (hunit_of_g_zero hg0)
    · exfalso
      have hfd : f.natDegree = 1 := by omega
      have hgd : g.natDegree = 1 := by omega
      have hf_lin := eq_C_mul_X_add_C_of_natDegree_eq_one f hfd
      have hg_lin := eq_C_mul_X_add_C_of_natDegree_eq_one g hgd
      have hprod : P = Polynomial.C (f.coeff 1 * g.coeff 1) * Polynomial.X ^ 2 +
          Polynomial.C (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * Polynomial.X +
          Polynomial.C (f.coeff 0 * g.coeff 0) := by
        calc P = f * g := hfg
          _ = (Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0)) *
                (Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0)) :=
                congrArg₂ (· * ·) hf_lin hg_lin
          _ = Polynomial.C (f.coeff 1 * g.coeff 1) * Polynomial.X ^ 2 +
                Polynomial.C (f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1) * Polynomial.X +
                Polynomial.C (f.coeff 0 * g.coeff 0) := by
                simp only [map_mul, map_add]
                ring
      have hc2 : f.coeff 1 * g.coeff 1 = 1 := by
        have hc := congrArg (fun q : Polynomial R => q.coeff 2) hprod
        dsimp only at hc
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc
        simpa using hc.symm
      have hc1 : f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 = 0 := by
        have hc := congrArg (fun q : Polynomial R => q.coeff 1) hprod
        dsimp only at hc
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc
        simpa using hc.symm
      have hc0 : f.coeff 0 * g.coeff 0 = A := by
        have hc := congrArg (fun q : Polynomial R => q.coeff 0) hprod
        dsimp only at hc
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc
        simpa using hc.symm
      apply hnsq (g.coeff 1 * f.coeff 0)
      linear_combination (g.coeff 1 * f.coeff 0) * hc1 - (f.coeff 0 * g.coeff 0) * hc2 - hc0

/- Prove that \( x^2 + y^2 - 1 \) is irreducible in \( \mathbb{Q}[x, y] \).-/
theorem irreducible_pow_two_add_pow_two_sub_one :
    Irreducible ((X 0) ^ 2 + (X 1) ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  have hPe : e ((X 0) ^ 2 + (X 1) ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) =
      Polynomial.X ^ 2 + Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℚ) ^ 2 - 1) := by
    rw [h1, map_sub, map_add, map_pow, map_pow, map_one,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
    simp only [map_sub, map_pow, map_one]
    ring
  refine (MulEquiv.irreducible_iff e).mp ?_
  rw [hPe]
  apply irreducible_X_sq_add_C
  intro B hBsq
  let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ))
  have hφX : φ (X 0) = Polynomial.X :=
    MvPolynomial.aeval_X (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ)) 0
  have hφB : (φ B) ^ 2 = 1 - Polynomial.X ^ 2 := by
    have h := congrArg φ hBsq
    simp only [map_pow, map_neg, map_sub, map_one, hφX] at h
    linear_combination h
  have hdeg_term : (Polynomial.C (-1 : ℚ) * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 (-1 : ℚ) (by norm_num)
  have hlc_rhs : (1 - Polynomial.X ^ 2 : Polynomial ℚ).leadingCoeff = -1 := by
    have hEq : (1 - Polynomial.X ^ 2 : Polynomial ℚ) =
        Polynomial.C (-1 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (1 : ℚ) := by
      simp only [map_neg, map_one]
      ring
    have hdeg2 : (1 - Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by
      rw [hEq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_term
      · rw [Polynomial.natDegree_C, hdeg_term]
        norm_num
    rw [Polynomial.leadingCoeff, hdeg2, hEq]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hlc : (φ B).leadingCoeff ^ 2 = -1 := by
    rw [← Polynomial.leadingCoeff_pow, hφB, hlc_rhs]
  nlinarith [sq_nonneg (φ B).leadingCoeff]
