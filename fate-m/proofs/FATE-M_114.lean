import Mathlib

/--
If $H$ and $K$ are subgroups of a group $G$, then $H \cup K$ cannot be a subgroup
unless $H \subseteq K$ or $K \subseteq H$.
-/
theorem union_subgroup_iff_le {G : Type*} [Group G] {A B : Subgroup G} :
    (∃ C : Subgroup G , C = (A ∪ B : Set G)) ↔ A ≤ B ∨ B ≤ A := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    rw [not_or] at h
    have hA : ∃ a, a ∈ A ∧ a ∉ B := by
      simpa [SetLike.le_def] using h.1
    have hB : ∃ b, b ∈ B ∧ b ∉ A := by
      simpa [SetLike.le_def] using h.2
    obtain ⟨a, haA, haB⟩ := hA
    obtain ⟨b, hbB, hbA⟩ := hB
    have haC : a ∈ (C : Set G) := by
      rw [hC]
      exact Or.inl haA
    have hbC : b ∈ (C : Set G) := by
      rw [hC]
      exact Or.inr hbB
    have habC : a * b ∈ (C : Set G) := C.mul_mem haC hbC
    have habU : a * b ∈ (A : Set G) ∨ a * b ∈ B := by
      have := habC
      rw [hC] at this
      simpa using this
    rcases habU with habA | habB
    · have hbA' : b ∈ A := by
        have := A.mul_mem (A.inv_mem haA) habA
        simpa using this
      exact hbA hbA'
    · have haB' : a ∈ B := by
        have := B.mul_mem habB (B.inv_mem hbB)
        simpa using this
      exact haB haB'
  · rintro (hAB | hBA)
    · refine ⟨B, ?_⟩
      ext x
      constructor
      · intro hx
        simp [hx]
      · intro hx
        rw [Set.mem_union] at hx
        rcases hx with hxA | hxB
        · exact hAB hxA
        · exact hxB
    · refine ⟨A, ?_⟩
      ext x
      constructor
      · intro hx
        simp [hx]
      · intro hx
        rw [Set.mem_union] at hx
        rcases hx with hxA | hxB
        · exact hxA
        · exact hBA hxB
