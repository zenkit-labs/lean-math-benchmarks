import Mathlib

/--
In a field $F$, as a ring, it has only ideals $(0)=\{0\},(1)=F$.
-/
theorem Field.ideal_eq_bot_or_top {F : Type*} [Field F] (I : Ideal F) : I = 0 ∨ I = ⊤ := by
  by_cases h : I = ⊥
  · exact Or.inl h
  · right
    have hxexists : ∃ x ∈ I, x ≠ 0 := by
      by_contra hne
      push_neg at hne
      apply h
      apply le_antisymm _ bot_le
      intro x hx
      exact hne x hx
    rcases hxexists with ⟨x, hxI, hx0⟩
    apply (Ideal.eq_top_iff_one I).mpr
    have h1 : x⁻¹ * x ∈ I := I.mul_mem_left x⁻¹ hxI
    simpa [inv_mul_cancel₀ hx0] using h1
