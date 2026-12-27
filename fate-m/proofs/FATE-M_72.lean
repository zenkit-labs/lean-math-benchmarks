import Mathlib

/--
Prove that if $G$ is a finite cyclic group with more than two elements,
then $G$ has more than one element whose order equals to $|G|$.
-/
theorem exists_elements_with_max_order {G : Type*} [Group G] [IsCyclic G] [Fintype G]
    (hG_card : Fintype.card G > 2) :
    ∃ a b : G, a ≠ b ∧ orderOf a = Fintype.card G ∧ orderOf b = Fintype.card G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at hg
  refine ⟨g, g⁻¹, ?_, hg, ?_⟩
  · intro h
    have h2 : g * g = 1 := by
      nth_rewrite 2 [h]
      exact mul_inv_cancel g
    have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using h2)
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) this
    omega
  · rw [orderOf_inv]
    exact hg
