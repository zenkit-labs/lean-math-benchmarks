import Mathlib

/--
Suppose $G$ is a group and $\alpha$ is an automorphism of G. Prove that if for any $g \in G, g^{-1} \alpha(g) \in Z(G)$, then for any $a $ in $G^{\prime}$, we have $\alpha(a)=a$.
-/
theorem fixedBy_commutator_of_conj_mem_center {G : Type*} [Group G] (α : G ≃* G)
    (h : ∀ g, g⁻¹ * α g ∈ Subgroup.center G) : ∀ a ∈ commutator G, α a = a := by
  let K : Subgroup G := α.toMonoidHom.eqLocus (MonoidHom.id G)
  have hle : commutator G ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro a ⟨x, y, rfl⟩
    change α ⁅x, y⁆ = ⁅x, y⁆
    rw [map_commutatorElement, commutatorElement_def, commutatorElement_def]
    set zx := x⁻¹ * α x
    set zy := y⁻¹ * α y
    have hzx : ∀ g, g * zx = zx * g := Subgroup.mem_center_iff.mp (h x)
    have hzy : ∀ g, g * zy = zy * g := Subgroup.mem_center_iff.mp (h y)
    have hαx : α x = x * zx := by simp [zx]
    have hαy : α y = y * zy := by simp [zy]
    calc α x * α y * (α x)⁻¹ * (α y)⁻¹
        = (x * zx) * (y * zy) * (x * zx)⁻¹ * (y * zy)⁻¹ := by rw [hαx, hαy]
      _ = x * (zx * (y * zy)) * zx⁻¹ * x⁻¹ * zy⁻¹ * y⁻¹ := by group
      _ = x * ((y * zy) * zx) * zx⁻¹ * x⁻¹ * zy⁻¹ * y⁻¹ := by rw [← hzx (y * zy)]
      _ = x * y * (zy * x⁻¹) * zy⁻¹ * y⁻¹ := by group
      _ = x * y * (x⁻¹ * zy) * zy⁻¹ * y⁻¹ := by rw [← hzy x⁻¹]
      _ = x * y * x⁻¹ * y⁻¹ := by group
  intro a ha
  exact hle ha
