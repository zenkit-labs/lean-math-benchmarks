import Mathlib

open Polynomial

/-- Show that $\mathbb{Z}[X]/(x^2+4)$ is not integrally closed. -/
theorem not_isIntegrallyClosed_adjoinRoot_pow_two_add_four :
    ¬ IsIntegrallyClosed (AdjoinRoot (X ^ 2 + C 4 : ℤ[X])) := by
  intro hic
  let g : ℤ[X] := X ^ 2 + C 4
  let R := AdjoinRoot g
  let α : R := AdjoinRoot.root g
  have h2_nzd : (2 : R) ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff]
    intro x hx
    revert hx
    induction x using AdjoinRoot.induction_on with
    | _ p =>
      intro hx
      have h2p : AdjoinRoot.mk g (C 2 * p) = 0 := by
        rw [map_mul, AdjoinRoot.mk_C, map_ofNat, mul_comm]
        exact hx
      rw [AdjoinRoot.mk_eq_zero] at h2p
      rcases h2p with ⟨r, hr⟩
      have hcoeff : ∀ k : ℕ, 2 * p.coeff (k + 2) = r.coeff k + 4 * r.coeff (k + 2) := by
        intro k
        have hc : (C 2 * p).coeff (k + 2) = (g * r).coeff (k + 2) :=
          congrArg (fun q : ℤ[X] => q.coeff (k + 2)) hr
        rw [coeff_C_mul] at hc
        dsimp [g] at hc
        rw [add_mul, coeff_add, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul, coeff_C_mul] at hc
        exact hc
      let r' : ℤ[X] := ⟨r.toFinsupp.mapRange (fun c : ℤ => c / 2) (by norm_num)⟩
      have hr'_eq : r = C 2 * r' := by
        ext k
        rw [coeff_C_mul]
        change r.coeff k = 2 * (r.toFinsupp.mapRange (fun c : ℤ => c / 2) (by norm_num) k)
        rw [Finsupp.mapRange_apply]
        change r.coeff k = 2 * (r.coeff k / 2)
        have := hcoeff k
        omega
      have hp_eq : p = g * r' := by
        ext k
        have hc : (C 2 * p).coeff k = (g * (C 2 * r')).coeff k := by
          rw [hr, ← hr'_eq]
        have hc2 : (g * (C 2 * r')).coeff k = (C 2 * (g * r')).coeff k := by
          rw [mul_left_comm]
        rw [hc2, coeff_C_mul, coeff_C_mul] at hc
        omega
      rw [AdjoinRoot.mk_eq_zero]
      exact ⟨r', hp_eq⟩
  have hα : α ^ 2 + 4 = 0 := by
    have h : AdjoinRoot.mk g (X ^ 2 + C 4) = 0 := AdjoinRoot.mk_self
    rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    have h4 : AdjoinRoot.of g 4 = (4 : R) := map_ofNat (AdjoinRoot.of g) 4
    rw [h4] at h
    exact h
  let x : FractionRing R := IsLocalization.mk' (FractionRing R) α ⟨2, h2_nzd⟩
  have hx_mul : algebraMap R (FractionRing R) 2 * x = algebraMap R (FractionRing R) α :=
    IsLocalization.mk'_spec' (FractionRing R) α ⟨2, h2_nzd⟩
  have hx_sq : x ^ 2 + 1 = 0 := by
    obtain ⟨u, hu⟩ := IsLocalization.map_units (FractionRing R) ⟨2, h2_nzd⟩
    have h2u : (u : FractionRing R) = algebraMap R (FractionRing R) 2 := hu
    have hmul0 : (u : FractionRing R) ^ 2 * (x ^ 2 + 1) = 0 := by
      calc (u : FractionRing R) ^ 2 * (x ^ 2 + 1)
          = ((u : FractionRing R) * x) ^ 2 + (u : FractionRing R) ^ 2 := by ring
        _ = (algebraMap R (FractionRing R) 2 * x) ^ 2 +
              (algebraMap R (FractionRing R) 2) ^ 2 := by rw [h2u]
        _ = (algebraMap R (FractionRing R) α) ^ 2 +
              (algebraMap R (FractionRing R) 2) ^ 2 := by rw [hx_mul]
        _ = algebraMap R (FractionRing R) (α ^ 2 + 4) := by
              rw [map_add, map_pow]
              have h4 : (4 : R) = 2 ^ 2 := by norm_num
              rw [h4, map_pow]
        _ = 0 := by rw [hα, map_zero]
    calc x ^ 2 + 1
        = (↑(u⁻¹ : (FractionRing R)ˣ) : FractionRing R) ^ 2 * ((u : FractionRing R) ^ 2 * (x ^ 2 + 1)) := by
          rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      _ = (↑(u⁻¹ : (FractionRing R)ˣ) : FractionRing R) ^ 2 * 0 := by rw [hmul0]
      _ = 0 := mul_zero _
  have hx_int : IsIntegral R x := by
    refine ⟨X ^ 2 + C 1, monic_X_pow_add_C (1 : R) (by norm_num : 2 ≠ 0), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]
    exact hx_sq
  obtain ⟨hinj, hcl⟩ := isIntegrallyClosedIn_iff.mp hic
  obtain ⟨y, hy⟩ := hcl hx_int
  have h2y_eq : (2 : R) * y = α := by
    apply hinj
    rw [map_mul, hy, hx_mul]
  revert h2y_eq
  induction y using AdjoinRoot.induction_on with
  | _ q =>
    intro h2y_eq
    have h0 : AdjoinRoot.mk g (C 2 * q - X) = 0 := by
      rw [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_ofNat]
      rw [h2y_eq, sub_self]
    rw [AdjoinRoot.mk_eq_zero] at h0
    rcases h0 with ⟨r, hr⟩
    have hc : (C 2 * q - X).coeff 1 = (g * r).coeff 1 :=
      congrArg (fun p : ℤ[X] => p.coeff 1) hr
    dsimp [g] at hc
    rw [coeff_sub, coeff_C_mul, coeff_X_one, add_mul, coeff_add, coeff_C_mul] at hc
    have hxr : (X ^ 2 * r).coeff 1 = 0 := by
      rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
    rw [hxr, zero_add] at hc
    omega
