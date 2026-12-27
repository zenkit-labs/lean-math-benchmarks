import Mathlib

open IntermediateField
/--Let \( \alpha \) be a non-zero complex number such that \( \alpha + \alpha^{-1} \) is contained
in a quadratic number field. Let \( L \) be the normal closure of \( \mathbb{Q}(\alpha) \). Show
that \( [L : \mathbb{Q}] \) divides \( 8 \).-/
theorem finrank_dvd_eight_of_add_inv_eq_algebraMap {α : ℂ} {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] (hk : Module.finrank ℚ K = 2) {a : K} (h : α + α⁻¹ = algebraMap K ℂ a)
    [Field L] [Algebra ℚ L] [IsNormalClosure ℚ ℚ⟮a⟯ L] : Module.finrank ℚ L ∣ 8 := by
  haveI : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have hmul : Module.finrank ℚ ℚ⟮a⟯ * Module.finrank ℚ⟮a⟯ K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ ℚ⟮a⟯ K
  have hdvd2 : Module.finrank ℚ ℚ⟮a⟯ ∣ 2 := ⟨Module.finrank ℚ⟮a⟯ K, by omega⟩
  have hle2 : Module.finrank ℚ ℚ⟮a⟯ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  haveI : IsNormalClosure ℚ ℚ⟮a⟯ ℚ⟮a⟯ := by
    refine ⟨fun x => ?_, ?_⟩
    · have hxint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      rw [← Polynomial.splits_id_iff_splits]
      have hdeg_le : (minpoly ℚ x).natDegree ≤ 2 := by
        have h1 := (IntermediateField.adjoin.finrank hxint).symm
        have h2 : Module.finrank ℚ ↥ℚ⟮x⟯ ≤ Module.finrank ℚ ↥ℚ⟮a⟯ :=
          Submodule.finrank_le (ℚ⟮x⟯.toSubalgebra.toSubmodule)
        exact h1.trans_le (h2.trans hle2)
      have hroot : ((minpoly ℚ x).map (algebraMap ℚ ℚ⟮a⟯)).IsRoot x := by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      rw [hq]
      apply Polynomial.splits_mul (RingHom.id ℚ⟮a⟯) (Polynomial.splits_X_sub_C _)
      apply Polynomial.splits_of_natDegree_le_one
      have hne : (minpoly ℚ x).map (algebraMap ℚ ℚ⟮a⟯) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hxint)
      have hqne : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact hne hq
      have hdeg_eq : ((minpoly ℚ x).map (algebraMap ℚ ℚ⟮a⟯)).natDegree =
          (Polynomial.X - Polynomial.C x).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hqne]
      rw [Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C] at hdeg_eq
      omega
    · rw [eq_top_iff]
      intro x _
      refine le_iSup (fun y : ℚ⟮a⟯ => IntermediateField.adjoin ℚ ((minpoly ℚ y).rootSet ℚ⟮a⟯)) x ?_
      apply IntermediateField.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
      exact minpoly.aeval ℚ x
  have e : L ≃ₐ[ℚ] ℚ⟮a⟯ := IsNormalClosure.equiv (F := ℚ) (K := ℚ⟮a⟯)
  rw [e.toLinearEquiv.finrank_eq]
  exact dvd_trans hdvd2 (by norm_num)
