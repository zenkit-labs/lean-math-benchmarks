import Mathlib

open scoped Pointwise

/--Suppose \( G \) is a group and \( H \) is a maximal subgroup of \( G \). Show that either \( Z(G)
\leq H \) or \( [G,G] \leq H \). (A maximal subgroup contains either the center or the commutator
 subgroup.)-/
theorem center_le_or_commutator_le_of_isCoatom {G : Type} [Group G] (H : Subgroup G)
    (h : IsCoatom H) : Subgroup.center G ≤ H ∨ commutator G ≤ H := by
  by_cases hZ : Subgroup.center G ≤ H
  · exact Or.inl hZ
  · right
    have hsup : H ⊔ Subgroup.center G = ⊤ := by
      apply h.2
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hZ
      exact le_sup_right.trans heq.symm.le
    haveI hHN : H.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff]
      exact eq_top_iff.mpr (hsup ▸ sup_le Subgroup.le_normalizer Subgroup.center_le_normalizer)
    have hmul : ((H ⊔ Subgroup.center G : Subgroup G) : Set G) =
        (H : Set G) * (Subgroup.center G : Set G) :=
      Subgroup.mul_normal H (Subgroup.center G)
    have decomp : ∀ x : G, ∃ k ∈ H, ∃ z ∈ Subgroup.center G, k * z = x := by
      intro x
      have hx : x ∈ ((H ⊔ Subgroup.center G : Subgroup G) : Set G) := by
        rw [hsup]
        trivial
      rw [hmul] at hx
      rcases hx with ⟨k, hk, z, hz, hkz⟩
      exact ⟨k, hk, z, hz, hkz⟩
    let q : G →* G ⧸ H := QuotientGroup.mk' H
    have hq_comm : ∀ x y : G, q (x * y) = q (y * x) := by
      intro x y
      rcases decomp x with ⟨kx, hkx, zx, hzx, rfl⟩
      rcases decomp y with ⟨ky, hky, zy, hzy, rfl⟩
      have hqkx : q kx = 1 := (QuotientGroup.eq_one_iff kx).mpr hkx
      have hqky : q ky = 1 := (QuotientGroup.eq_one_iff ky).mpr hky
      have hcomm : zx * zy = zy * zx := (Subgroup.mem_center_iff.mp hzx zy).symm
      calc
        q ((kx * zx) * (ky * zy)) = (q kx * q zx) * (q ky * q zy) := by simp [map_mul]
        _ = q zx * q zy := by rw [hqkx, hqky, one_mul, one_mul]
        _ = q (zx * zy) := (map_mul q zx zy).symm
        _ = q (zy * zx) := by rw [hcomm]
        _ = q zy * q zx := map_mul q zy zx
        _ = (q ky * q zy) * (q kx * q zx) := by rw [hqkx, hqky, one_mul, one_mul]
        _ = q ((ky * zy) * (kx * zx)) := by simp [map_mul]
    rw [commutator_eq_closure, Subgroup.closure_le]
    intro c hc
    rw [commutatorSet_def] at hc
    rcases hc with ⟨x, y, rfl⟩
    change ⁅x, y⁆ ∈ H
    rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker]
    change q ⁅x, y⁆ = 1
    rw [commutatorElement_def]
    calc
      q (x * y * x⁻¹ * y⁻¹) = q (x * y) * (q x)⁻¹ * (q y)⁻¹ := by simp [map_mul, map_inv]
      _ = q (y * x) * (q x)⁻¹ * (q y)⁻¹ := by rw [hq_comm x y]
      _ = q y * q x * (q x)⁻¹ * (q y)⁻¹ := by rw [map_mul]
      _ = 1 := by group
