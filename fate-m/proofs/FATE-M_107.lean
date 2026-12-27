import Mathlib

/--
Prove that for any permutation $\sigma, \sigma \tau \sigma^{-1}$ is a transposition if $\tau$ is a transposition.
-/
theorem cong_isSwap_of_Swap {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (g : Equiv.Perm α)
    (hg : Equiv.Perm.IsSwap g) : Equiv.Perm.IsSwap (f * g * f⁻¹) := by
  rcases hg with ⟨a, b, hab, rfl⟩
  refine ⟨f a, f b, fun h => hab (f.injective h), ?_⟩
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_apply_self]
  by_cases hx : x = f a
  · subst hx
    simp [Equiv.swap_apply_left]
  · by_cases hx' : x = f b
    · subst hx'
      simp [Equiv.swap_apply_right]
    · have hfa : f⁻¹ x ≠ a := by
        intro h
        apply hx
        calc x = f (f⁻¹ x) := (f.apply_symm_apply x).symm
          _ = f a := by rw [h]
      have hfb : f⁻¹ x ≠ b := by
        intro h
        apply hx'
        calc x = f (f⁻¹ x) := (f.apply_symm_apply x).symm
          _ = f b := by rw [h]
      simp [Equiv.swap_apply_def, hfa, hfb, hx, hx']
