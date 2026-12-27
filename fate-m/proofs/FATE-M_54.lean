import Mathlib

/--
Prove that if $G$ is a cyclic group and $|G| \geq 3$, then $G$ has at least 2 generators.
-/
theorem exist_two_generators {G : Type*} [Group G] [Fintype G] [hc : IsCyclic G]
    (h : Fintype.card G ≥ 3) :
    ∃ g₁ g₂ : G, g₁ ≠ g₂ ∧ Subgroup.zpowers g₁ = ⊤ ∧ Subgroup.zpowers g₂ = ⊤ := by
  obtain ⟨g, hg⟩ := hc.exists_generator
  have htop : Subgroup.zpowers g = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => hg x
  have hord : orderOf g = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hne : g ≠ g⁻¹ := by
    intro heq
    have hm := congrArg (fun x => g * x) heq.symm
    change g * g⁻¹ = g * g at hm
    have h2 : g ^ 2 = 1 := by
      rw [sq, ← hm, mul_inv_cancel]
    have ho2 : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by norm_num) h2
    have hc2 : Fintype.card G ≤ 2 := by
      rw [← hord]
      exact ho2
    omega
  refine ⟨g, g⁻¹, hne, htop, ?_⟩
  rw [Subgroup.zpowers_inv]
  exact htop
