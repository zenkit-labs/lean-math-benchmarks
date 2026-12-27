import Mathlib

open MvPolynomial Ideal

private noncomputable def mvFin2EquivPolyPoly (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃+* Polynomial (Polynomial R) where
  toFun := MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun k : Fin 2 => if k = 0 then Polynomial.X else Polynomial.C Polynomial.X)
  invFun := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 1)) (X 0)
  left_inv := by
    intro p
    change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 1)) (X 0)).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun k : Fin 2 => if k = 0 then Polynomial.X else Polynomial.C Polynomial.X)) p =
      RingHom.id _ p
    congr 1
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp
    · intro k
      fin_cases k <;> simp
  right_inv := by
    intro p
    change (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun k : Fin 2 => if k = 0 then Polynomial.X else Polynomial.C Polynomial.X)).comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 1)) (X 0)) p =
      RingHom.id _ p
    congr 1
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext r
        simp
      · simp
    · simp
  map_mul' := _root_.map_mul _
  map_add' := _root_.map_add _

private lemma inj_lin_comb {i j a₁ a₂ b₁ b₂ : ℕ} (hi : 0 < i) (hcop : Nat.Coprime i j)
    (ha₁ : a₁ < i) (ha₂ : a₂ < i) (heq : b₁ * i + a₁ * j = b₂ * i + a₂ * j) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases le_total a₁ a₂ with hle | hle
    · have hb : b₂ ≤ b₁ := by nlinarith
      have hmul : (a₂ - a₁) * j = (b₁ - b₂) * i := by
        zify [hle, hb]
        zify at heq
        linarith
      have hdvd : i ∣ (a₂ - a₁) * j := ⟨b₁ - b₂, by linarith⟩
      have hdvd' : i ∣ a₂ - a₁ := hcop.dvd_of_dvd_mul_right hdvd
      have hzero : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
    · have hb : b₁ ≤ b₂ := by nlinarith
      have hmul : (a₁ - a₂) * j = (b₂ - b₁) * i := by
        zify [hle, hb]
        zify at heq
        linarith
      have hdvd : i ∣ (a₁ - a₂) * j := ⟨b₂ - b₁, by linarith⟩
      have hdvd' : i ∣ a₁ - a₂ := hcop.dvd_of_dvd_mul_right hdvd
      have hzero : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  refine ⟨ha, ?_⟩
  rw [ha] at heq
  have hb : b₁ * i = b₂ * i := by omega
  exact Nat.eq_of_mul_eq_mul_right hi hb

/- Let \( R \) be an integral domain and let \( i, j \) be relatively prime integers. Prove that the ideal \( (x^i - y^j) \) is a prime ideal in \( R[x, y] \).-/
theorem span_pow_sub_pow_isPrime_of_coprime {R : Type} [CommRing R] [IsDomain R] {i j : ℕ}
    (hi : i > 0) (hj : j > 0) (h : Nat.Coprime i j) :
    (span {(X 0 ^ i - X 1 ^ j : MvPolynomial (Fin 2) R)}).IsPrime := by
  let e := mvFin2EquivPolyPoly R
  let φ : Polynomial (Polynomial R) →+* Polynomial R :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ i))
      (Polynomial.X ^ j)
  let ψ : MvPolynomial (Fin 2) R →+* Polynomial R := φ.comp e.toRingHom
  let g : Polynomial (Polynomial R) := Polynomial.X ^ i - Polynomial.C (Polynomial.X ^ j)
  have he_gen : e (X 0 ^ i - X 1 ^ j) = g := by
    simp [e, mvFin2EquivPolyPoly, g]
  have hφ_g : φ g = 0 := by
    let φ₀ : Polynomial R →+* Polynomial R :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ i)
    change Polynomial.eval₂ φ₀ (Polynomial.X ^ j : Polynomial R) g = 0
    dsimp only [g]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (Polynomial.X ^ j : Polynomial R) ^ i -
      Polynomial.eval₂ (Polynomial.C : R →+* Polynomial R) (Polynomial.X ^ i) (Polynomial.X ^ j) = 0
    rw [Polynomial.eval₂_X_pow, ← pow_mul, ← pow_mul, mul_comm, sub_self]
  have hdeg_lt : (Polynomial.C (Polynomial.X ^ j) : Polynomial (Polynomial R)).degree <
      (Polynomial.X ^ i : Polynomial (Polynomial R)).degree := by
    calc (Polynomial.C (Polynomial.X ^ j) : Polynomial (Polynomial R)).degree
        ≤ 0 := Polynomial.degree_C_le
      _ < (i : WithBot ℕ) := by exact_mod_cast hi
      _ = (Polynomial.X ^ i : Polynomial (Polynomial R)).degree := (Polynomial.degree_X_pow i).symm
  have hg_monic : g.Monic := (Polynomial.monic_X_pow i).sub_of_left hdeg_lt
  have hg_deg : g.degree = (i : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
  have hker : span {(X 0 ^ i - X 1 ^ j : MvPolynomial (Fin 2) R)} = RingHom.ker ψ := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change φ (e (X 0 ^ i - X 1 ^ j)) = 0
      rw [he_gen, hφ_g]
    · intro f hf
      rw [RingHom.mem_ker] at hf
      set p := e f
      have hφ_p : φ p = 0 := hf
      set q := p /ₘ g
      set r := p %ₘ g
      have hdiv : r + g * q = p := Polynomial.modByMonic_add_div p hg_monic
      have hφ_r : φ r = 0 := by
        have h1 : φ (r + g * q) = φ p := congr_arg φ hdiv
        rw [_root_.map_add, _root_.map_mul, hφ_g, zero_mul, add_zero, hφ_p] at h1
        exact h1
      have hr_deg : r.degree < (i : WithBot ℕ) := by
        rw [← hg_deg]
        exact Polynomial.degree_modByMonic_lt p hg_monic
      have hr_coeff_zero : ∀ k, i ≤ k → r.coeff k = 0 := by
        intro k hk
        apply Polynomial.coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le hr_deg (by exact_mod_cast hk)
      have hr_supp_lt : ∀ k ∈ r.support, k < i := by
        intro k hk
        by_contra hge
        exact Polynomial.mem_support_iff.mp hk (hr_coeff_zero k (by omega))
      have hφ_expand : φ r = ∑ k ∈ r.support, ∑ m ∈ (r.coeff k).support,
          Polynomial.C ((r.coeff k).coeff m) * Polynomial.X ^ (m * i + k * j) := by
        change Polynomial.eval₂ (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ i))
          (Polynomial.X ^ j) r = _
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        apply Finset.sum_congr rfl
        intro k _
        change Polynomial.eval₂ Polynomial.C (Polynomial.X ^ i) (r.coeff k) *
          (Polynomial.X ^ j) ^ k = _
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, mul_comm i m, mul_comm j k]
      have hr_zero : r = 0 := by
        ext a b
        simp only [Polynomial.coeff_zero]
        by_cases ha : a < i
        · have hcoeff_eq : (φ r).coeff (b * i + a * j) = (r.coeff a).coeff b := by
            rw [hφ_expand, Polynomial.finset_sum_coeff]
            simp_rw [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
            by_cases ha_mem : a ∈ r.support
            · rw [Finset.sum_eq_single a]
              · by_cases hb_mem : b ∈ (r.coeff a).support
                · rw [Finset.sum_eq_single b]
                  · simp
                  · intro m hm hmb
                    rw [if_neg]
                    intro heq
                    exact hmb (inj_lin_comb hi h ha (hr_supp_lt a ha_mem) heq).2.symm
                  · intro hb_not; exact absurd hb_mem hb_not
                · rw [Polynomial.not_mem_support_iff.mp hb_mem]
                  apply Finset.sum_eq_zero
                  intro m hm
                  rw [if_neg]
                  intro heq
                  have hbm := (inj_lin_comb hi h ha (hr_supp_lt a ha_mem) heq).2
                  exact hb_mem (hbm ▸ hm)
              · intro k hk hka
                apply Finset.sum_eq_zero
                intro m _
                rw [if_neg]
                intro heq
                exact hka (inj_lin_comb hi h ha (hr_supp_lt k hk) heq).1.symm
              · intro ha_not; exact absurd ha_mem ha_not
            · rw [Polynomial.not_mem_support_iff.mp ha_mem, Polynomial.coeff_zero]
              apply Finset.sum_eq_zero
              intro k hk
              apply Finset.sum_eq_zero
              intro m _
              rw [if_neg]
              intro heq
              have hka := (inj_lin_comb hi h ha (hr_supp_lt k hk) heq).1
              exact ha_mem (hka ▸ hk)
          rw [← hcoeff_eq, hφ_r, Polynomial.coeff_zero]
        · rw [hr_coeff_zero a (by omega), Polynomial.coeff_zero]
      rw [hr_zero, zero_add] at hdiv
      have hf_eq : f = (X 0 ^ i - X 1 ^ j) * e.symm q := by
        apply e.injective
        rw [_root_.map_mul, he_gen, e.apply_symm_apply, hdiv]
      rw [Ideal.mem_span_singleton]
      exact ⟨e.symm q, hf_eq⟩
  rw [hker]
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 2) R) ∈ RingHom.ker ψ := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · intro a b hab
    rw [RingHom.mem_ker, _root_.map_mul, mul_eq_zero] at hab
    exact hab
