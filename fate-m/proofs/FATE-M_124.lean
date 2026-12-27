import Mathlib

/--
Let $G = G_{1} \times G_{2}$, and let $H \triangleleft G$ be a normal subgroup such that
$H \cap G_{i} = \{1\}$ for $i = 1, 2$. Prove that $H \leq Z(G)$.
-/
theorem mem_center_of_inter_eq_bot {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) (H_Normal : H.Normal)
    (h₁ : H ⊓ (Subgroup.prod ⊤ ⊥) = ⊥) (h₂ : H ⊓ (Subgroup.prod ⊥ ⊤) = ⊥) :
    H ≤ Subgroup.center (G₁ × G₂) := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  rcases h with ⟨a, b⟩
  intro g
  rcases g with ⟨x, y⟩
  ext
  · have hconj : (x, (1 : G₂)) * (a, b) * (x, (1 : G₂))⁻¹ ∈ H :=
      H_Normal.conj_mem (a, b) hh (x, 1)
    have hq : (x * a * x⁻¹ * a⁻¹, (1 : G₂)) ∈ H := by
      have hmul := H.mul_mem hconj (H.inv_mem hh)
      simpa [mul_assoc] using hmul
    have hqbot : (x * a * x⁻¹ * a⁻¹, (1 : G₂)) ∈ (⊥ : Subgroup (G₁ × G₂)) := by
      have hm : (x * a * x⁻¹ * a⁻¹, (1 : G₂)) ∈
          H ⊓ (Subgroup.prod ⊤ (⊥ : Subgroup G₂)) := by
        refine ⟨hq, ?_⟩
        exact Subgroup.mem_prod.mpr ⟨by simp, by simp⟩
      simpa [h₁] using hm
    have hcomp : x * a * x⁻¹ * a⁻¹ = 1 := by
      have := congrArg Prod.fst (Subgroup.mem_bot.mp hqbot)
      simpa using this
    have h' : x * a * x⁻¹ = a := by
      calc
        x * a * x⁻¹ = (x * a * x⁻¹ * a⁻¹) * a := by group
        _ = 1 * a := by rw [hcomp]
        _ = a := one_mul a
    calc
      x * a = (x * a * x⁻¹) * x := by group
      _ = a * x := by rw [h']
  · have hconj : ((1 : G₁), y) * (a, b) * ((1 : G₁), y)⁻¹ ∈ H :=
      H_Normal.conj_mem (a, b) hh (1, y)
    have hq : ((1 : G₁), y * b * y⁻¹ * b⁻¹) ∈ H := by
      have hmul := H.mul_mem hconj (H.inv_mem hh)
      simpa [mul_assoc] using hmul
    have hqbot : ((1 : G₁), y * b * y⁻¹ * b⁻¹) ∈ (⊥ : Subgroup (G₁ × G₂)) := by
      have hm : ((1 : G₁), y * b * y⁻¹ * b⁻¹) ∈
          H ⊓ (Subgroup.prod (⊥ : Subgroup G₁) ⊤) := by
        refine ⟨hq, ?_⟩
        exact Subgroup.mem_prod.mpr ⟨by simp, by simp⟩
      simpa [h₂] using hm
    have hcomp : y * b * y⁻¹ * b⁻¹ = 1 := by
      have := congrArg Prod.snd (Subgroup.mem_bot.mp hqbot)
      simpa using this
    have h' : y * b * y⁻¹ = b := by
      calc
        y * b * y⁻¹ = (y * b * y⁻¹ * b⁻¹) * b := by group
        _ = 1 * b := by rw [hcomp]
        _ = b := one_mul b
    calc
      y * b = (y * b * y⁻¹) * y := by group
      _ = b * y := by rw [h']
