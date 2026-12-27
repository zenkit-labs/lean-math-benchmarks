import Mathlib

open Pointwise

private lemma mem_smul_carrier_iff {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ a • H.carrier ↔ a⁻¹ * x ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro hx
    refine ⟨a⁻¹ * x, hx, ?_⟩
    simp

private lemma mem_smul_coe_iff {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ a • (H : Set G) ↔ a⁻¹ * x ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro hx
    refine ⟨a⁻¹ * x, hx, ?_⟩
    simp

/--
In a group $G$, show that the intersection of a left coset of $H \leqq G$ and a left coset of
$K \leqq G$ is either empty or a left coset of $H \cap K$.
-/
theorem leftCoset_inter_eq_bot_or_eq_leftCoset {G : Type*} [Group G] (H K : Subgroup G) (a b : G) :
    (a • H.carrier) ∩ (b • K) = ⊥ ∨ ∃ c : G,  (a • H.carrier) ∩ (b • K) = c • (H ⊓ K) := by
  by_cases h : (a • H.carrier) ∩ (b • K) = ⊥
  · exact Or.inl h
  · right
    obtain ⟨c, hc⟩ : ((a • H.carrier) ∩ (b • K)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      simpa using h
    have hcH : a⁻¹ * c ∈ H := (mem_smul_carrier_iff H a c).mp hc.1
    have hcK : b⁻¹ * c ∈ K := (mem_smul_coe_iff K b c).mp hc.2
    have hH_iff : ∀ x : G, a⁻¹ * x ∈ H ↔ c⁻¹ * x ∈ H := by
      intro x
      constructor
      · intro hx
        have := H.mul_mem (H.inv_mem hcH) hx
        simpa [mul_assoc] using this
      · intro hx
        have := H.mul_mem hcH hx
        simpa [mul_assoc] using this
    have hK_iff : ∀ x : G, b⁻¹ * x ∈ K ↔ c⁻¹ * x ∈ K := by
      intro x
      constructor
      · intro hx
        have := K.mul_mem (K.inv_mem hcK) hx
        simpa [mul_assoc] using this
      · intro hx
        have := K.mul_mem hcK hx
        simpa [mul_assoc] using this
    refine ⟨c, ?_⟩
    ext x
    calc
      x ∈ (a • H.carrier) ∩ (b • K) ↔
          x ∈ a • H.carrier ∧ x ∈ b • (K : Set G) := by rw [Set.mem_inter_iff]
      _ ↔ a⁻¹ * x ∈ H ∧ b⁻¹ * x ∈ K := by
        rw [mem_smul_carrier_iff H a x, mem_smul_coe_iff K b x]
      _ ↔ c⁻¹ * x ∈ H ∧ c⁻¹ * x ∈ K := by rw [hH_iff x, hK_iff x]
      _ ↔ c⁻¹ * x ∈ H ⊓ K := by rw [Subgroup.mem_inf]
      _ ↔ x ∈ c • ((H ⊓ K : Subgroup G) : Set G) := by rw [mem_smul_coe_iff (H ⊓ K) c x]
