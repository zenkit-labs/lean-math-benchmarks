import Mathlib

/--
Show that if $G$ is a group and $H_{1}, H_{2}$ are proper subgroups, then it is impossible that $G=H_{1} \cup H_{2}$.
-/
theorem Subgroup.union_neq_top {G : Type*} [Group G] (H₁ H₂ : Subgroup G) (p₁ : H₁ ≠ ⊤) (p₂ : H₂ ≠ ⊤) :
    ¬ (H₁.carrier ∪ H₂.carrier = ⊤) := by
  intro hcover
  have h1 : ∃ a : G, a ∉ H₁ := by
    by_contra h
    push_neg at h
    apply p₁
    ext x
    simp [h x]
  have h2 : ∃ b : G, b ∉ H₂ := by
    by_contra h
    push_neg at h
    apply p₂
    ext x
    simp [h x]
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have ha_union : a ∈ H₁.carrier ∪ H₂.carrier := by
    rw [hcover]
    trivial
  have ha2 : a ∈ H₂ := by
    rcases ha_union with ha1 | ha2
    · exact False.elim (ha ha1)
    · exact ha2
  have hb_union : b ∈ H₁.carrier ∪ H₂.carrier := by
    rw [hcover]
    trivial
  have hb1 : b ∈ H₁ := by
    rcases hb_union with hb1 | hb2
    · exact hb1
    · exact False.elim (hb hb2)
  have hab_union : a * b ∈ H₁.carrier ∪ H₂.carrier := by
    rw [hcover]
    trivial
  rcases hab_union with hab1 | hab2
  · have hmem : (a * b) * b⁻¹ ∈ H₁ := H₁.mul_mem hab1 (H₁.inv_mem hb1)
    have heq : (a * b) * b⁻¹ = a := by group
    rw [heq] at hmem
    exact ha hmem
  · have hmem : a⁻¹ * (a * b) ∈ H₂ := H₂.mul_mem (H₂.inv_mem ha2) hab2
    have heq : a⁻¹ * (a * b) = b := by group
    rw [heq] at hmem
    exact hb hmem
