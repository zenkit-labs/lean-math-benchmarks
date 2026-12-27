import Mathlib

/-- Prove that every field automorphism of $\mathbb{R}$ that fixes $\mathbb{Q}$ is trivial. -/
theorem real_algEquiv_eq_one (f : ℝ ≃ₐ[ℚ] ℝ) : f = 1 := by
  have forward : ∀ (g : ℝ ≃ₐ[ℚ] ℝ) (x : ℝ), 0 ≤ x → 0 ≤ g x := by
    intro g x hx
    have hx' : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx).symm
    rw [hx']
    rw [map_pow]
    exact sq_nonneg _
  have nonneg_iff : ∀ x : ℝ, 0 ≤ x ↔ 0 ≤ f x := by
    intro x
    constructor
    · exact forward f x
    · intro hx
      have h := forward f.symm (f x) hx
      simpa using h
  have mono : ∀ {x y : ℝ}, x ≤ y → f x ≤ f y := by
    intro x y hxy
    have h : 0 ≤ y - x := sub_nonneg.mpr hxy
    have h' : 0 ≤ f (y - x) := (nonneg_iff (y - x)).mp h
    rw [map_sub] at h'
    exact sub_nonneg.mp h'
  ext x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have hq : f (q : ℝ) = (q : ℝ) := f.commutes q
    have hmono := mono (le_of_lt h2)
    rw [hq] at hmono
    exact (not_le_of_gt h1) hmono
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hgt
    have hq : f (q : ℝ) = (q : ℝ) := f.commutes q
    have hmono := mono (le_of_lt h1)
    rw [hq] at hmono
    exact (not_le_of_gt h2) hmono
