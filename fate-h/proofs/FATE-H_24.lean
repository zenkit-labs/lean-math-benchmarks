import Mathlib

/--
Prove that $\mathbb{Q}/\mathbb{Z}$ has no proper subgroups of finite index.
-/
theorem eq_top_of_finiteIndex (H : AddSubgroup (ℚ ⧸ (Int.castAddHom ℚ).range)) (h_fin : H.FiniteIndex) :
    H = ⊤ := by
  have hN : H.index ≠ 0 := h_fin.finiteIndex
  have hN_q : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  apply AddSubgroup.ext
  intro x
  simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  let b : ℚ ⧸ (Int.castAddHom ℚ).range := QuotientAddGroup.mk (q / (H.index : ℚ))
  have hq : H.index • (q / (H.index : ℚ)) = q := by
    rw [nsmul_eq_mul, mul_div_cancel₀ q hN_q]
  have hb : H.index • b = QuotientAddGroup.mk q := by
    calc H.index • b
        = QuotientAddGroup.mk' (Int.castAddHom ℚ).range (H.index • (q / (H.index : ℚ))) :=
          (map_nsmul (QuotientAddGroup.mk' (Int.castAddHom ℚ).range) H.index (q / (H.index : ℚ))).symm
      _ = QuotientAddGroup.mk q := by rw [hq]; rfl
  have hmem : H.index • b ∈ H := AddSubgroup.nsmul_index_mem H b
  rwa [hb] at hmem
