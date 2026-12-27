import Mathlib

/--
Show that $\operatorname{Aut}(\mathbb{Q})$ is a group with only a single element.
-/
theorem ringAut_rat_card_eq_one : Nat.card (RingAut ℚ) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun f g => ?_⟩
    ext q
    simp
  · exact ⟨RingEquiv.refl ℚ⟩
